module

public import RieszChaos.ProofsB.S10.S10Rows
public import RieszChaos.ProofsB.IndAPi

@[expose] public section
/-!
# Product-law Fubini engine for the S10 `r = 1` row

* `lintegral_productLaw_marginal`: change of variables for an injective
  family of labels under `productLaw = Measure.pi`.
* `lintegral_pi3_eq_iterated`, `lintegral_pi4_eq_iterated`: expansion of a
  finite product-measure lintegral into nested one-particle integrals.
* abstract star and chain bounds used on the distinct-index sectors.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

lemma inda_lintegral_marginal {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {M N : Type*} [Fintype M] [Fintype N]
    (g : M → N) (hg : Function.Injective g)
    (F : (M → X) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ W : N → X, F (fun j => W (g j)) ∂(Measure.pi fun _ : N => μ) =
      ∫⁻ x : M → X, F x ∂(Measure.pi fun _ : M => μ) := by
  have hmeas : Measurable (fun (x : N → X) (j : M) => x (g j)) :=
    Measurable.of_eval (fun j => measurable_pi_apply (g j))
  calc ∫⁻ W : N → X, F (fun j => W (g j)) ∂(Measure.pi fun _ : N => μ)
      = ∫⁻ W : N → X, F ((fun (x : N → X) (j : M) => x (g j)) W)
          ∂(Measure.pi fun _ : N => μ) := rfl
    _ = ∫⁻ x : M → X, F x
          ∂(Measure.map (fun (x : N → X) (j : M) => x (g j))
            (Measure.pi fun _ : N => μ)) :=
        (lintegral_map hF hmeas).symm
    _ = ∫⁻ x : M → X, F x ∂(Measure.pi fun _ : M => μ) := by
        rw [inda_pi_map_comp_injective μ g hg]

/-- `Fin.cons` is measurable as a map from `Phase × (Fin n → Phase)`. -/
lemma measurable_fin_cons {n : ℕ} :
    Measurable (fun p : Phase × (Fin n → Phase) =>
      Fin.cons (α := fun _ : Fin (n + 1) => Phase) p.1 p.2) := by
  refine Measurable.of_eval (fun i => ?_)
  refine Fin.cases ?_ ?_ i
  · simpa using measurable_fst
  · intro j
    exact (measurable_pi_apply j).comp measurable_snd

lemma measurable_fin_cons_left {n : ℕ} (z0 : Phase) :
    Measurable (fun y : Fin n → Phase =>
      Fin.cons (α := fun _ : Fin (n + 1) => Phase) z0 y) := by
  refine Measurable.of_eval (fun i => ?_)
  refine Fin.cases ?_ ?_ i
  · simpa using (measurable_const : Measurable fun _ : Fin n → Phase => z0)
  · intro j
    exact measurable_pi_apply j

set_option backward.isDefEq.respectTransparency false in
lemma lintegral_pi_fin_succ (μ : Measure Phase) [IsProbabilityMeasure μ] {n : ℕ}
    (F : (Fin (n + 1) → Phase) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : Fin (n + 1) → Phase, F x ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫⁻ p : Phase × (Fin n → Phase),
        F (Fin.cons (α := fun _ : Fin (n + 1) => Phase) p.1 p.2)
        ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) := by
  have hpi := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  rw [← hpi.lintegral_comp' hF.aemeasurable]
  congr 1
  funext p
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

lemma lintegral_pi_fin_one (μ : Measure Phase) [IsProbabilityMeasure μ]
    (G : (Fin 1 → Phase) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ y : Fin 1 → Phase, G y ∂(Measure.pi fun _ : Fin 1 => μ) =
      ∫⁻ z : Phase, G (fun _ => z) ∂μ := by
  have hpi := measurePreserving_piUnique (fun _ : Fin 1 => μ)
  have hG' : Measurable (fun z : Phase => G (fun _ : Fin 1 => z)) :=
    hG.comp (Measurable.of_eval (fun _ => measurable_id))
  rw [← hpi.lintegral_comp' hG'.aemeasurable]
  congr 1
  funext z
  congr 1
  funext i
  fin_cases i
  rfl

lemma lintegral_pi2_iterated (μ : Measure Phase) [IsProbabilityMeasure μ]
    (F : (Fin 2 → Phase) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : Fin 2 → Phase, F x ∂(Measure.pi fun _ : Fin 2 => μ) =
      ∫⁻ z0 : Phase, ∫⁻ z1 : Phase,
        F (fun i : Fin 2 => if i = 0 then z0 else z1) ∂μ ∂μ := by
  rw [lintegral_pi_fin_succ μ F hF]
  have hprod := lintegral_prod (μ := μ) (ν := Measure.pi fun _ : Fin 1 => μ)
    (f := fun p : Phase × (Fin 1 → Phase) =>
      F (Fin.cons (α := fun _ : Fin 2 => Phase) p.1 p.2))
    (hF.comp (measurable_fin_cons (n := 1))).aemeasurable
  rw [hprod]
  congr 1
  funext z0
  rw [lintegral_pi_fin_one μ
    (fun y : Fin 1 → Phase => F (Fin.cons z0 y))
    (hF.comp (measurable_fin_cons_left z0))]
  congr 1
  funext z1
  congr 1
  funext i
  fin_cases i <;> rfl

lemma lintegral_pi3_iterated (μ : Measure Phase) [IsProbabilityMeasure μ]
    (F : (Fin 3 → Phase) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : Fin 3 → Phase, F x ∂(Measure.pi fun _ : Fin 3 => μ) =
      ∫⁻ z0 : Phase, ∫⁻ z1 : Phase, ∫⁻ z2 : Phase,
        F (fun i : Fin 3 => if i = 0 then z0 else if i = 1 then z1 else z2)
        ∂μ ∂μ ∂μ := by
  rw [lintegral_pi_fin_succ μ F hF]
  have hprod := lintegral_prod (μ := μ) (ν := Measure.pi fun _ : Fin 2 => μ)
    (f := fun p : Phase × (Fin 2 → Phase) =>
      F (Fin.cons (α := fun _ : Fin 3 => Phase) p.1 p.2))
    (hF.comp (measurable_fin_cons (n := 2))).aemeasurable
  rw [hprod]
  congr 1
  funext z0
  have hF2 : Measurable (fun y : Fin 2 → Phase => F (Fin.cons z0 y)) :=
    hF.comp (measurable_fin_cons_left z0)
  rw [lintegral_pi2_iterated μ (fun y => F (Fin.cons z0 y)) hF2]
  congr 1
  funext z1
  congr 1
  funext z2
  congr 1
  funext i
  fin_cases i <;> rfl

lemma lintegral_pi4_iterated (μ : Measure Phase) [IsProbabilityMeasure μ]
    (F : (Fin 4 → Phase) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : Fin 4 → Phase, F x ∂(Measure.pi fun _ : Fin 4 => μ) =
      ∫⁻ z0 : Phase, ∫⁻ z1 : Phase, ∫⁻ z2 : Phase, ∫⁻ z3 : Phase,
        F (fun i : Fin 4 => if i = 0 then z0 else if i = 1 then z1 else
          if i = 2 then z2 else z3) ∂μ ∂μ ∂μ ∂μ := by
  rw [lintegral_pi_fin_succ μ F hF]
  have hprod := lintegral_prod (μ := μ) (ν := Measure.pi fun _ : Fin 3 => μ)
    (f := fun p : Phase × (Fin 3 → Phase) =>
      F (Fin.cons (α := fun _ : Fin 4 => Phase) p.1 p.2))
    (hF.comp (measurable_fin_cons (n := 3))).aemeasurable
  rw [hprod]
  congr 1
  funext z0
  have hF3 : Measurable (fun y : Fin 3 → Phase => F (Fin.cons z0 y)) :=
    hF.comp (measurable_fin_cons_left z0)
  rw [lintegral_pi3_iterated μ (fun y => F (Fin.cons z0 y)) hF3]
  congr 1
  funext z1
  congr 1
  funext z2
  congr 1
  funext z3
  congr 1
  funext i
  fin_cases i <;> rfl

/-! ## Abstract star and chain bounds -/

lemma star2_iterated_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    (w : Phase → ℝ≥0∞) (f g : Phase → Phase → ℝ≥0∞)
    (hw : Measurable w) (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    {A B C : ℝ≥0∞}
    (hwint : ∫⁻ c : Phase, w c ∂μ ≤ C)
    (hfA : ∀ c : Phase, ∫⁻ z : Phase, f z c ∂μ ≤ A)
    (hgB : ∀ c : Phase, ∫⁻ z : Phase, g z c ∂μ ≤ B) :
    ∫⁻ c : Phase, ∫⁻ z1 : Phase, ∫⁻ z2 : Phase,
      w c * f z1 c * g z2 c ∂μ ∂μ ∂μ ≤ C * A * B := by
  have hfmeas : ∀ c, Measurable (fun z => f z c) := fun c =>
    hf.comp (measurable_id.prodMk measurable_const)
  have hgmeas : ∀ c, Measurable (fun z => g z c) := fun c =>
    hg.comp (measurable_id.prodMk measurable_const)
  calc ∫⁻ c, ∫⁻ z1, ∫⁻ z2, w c * f z1 c * g z2 c ∂μ ∂μ ∂μ
      ≤ ∫⁻ c, ∫⁻ z1, (w c * f z1 c) * B ∂μ ∂μ := by
        refine lintegral_mono fun c => lintegral_mono fun z1 => ?_
        have h1 : Measurable (fun z2 => (w c * f z1 c) * g z2 c) :=
          measurable_const.mul (hgmeas c)
        calc ∫⁻ z2, (w c * f z1 c) * g z2 c ∂μ
            = (w c * f z1 c) * ∫⁻ z2, g z2 c ∂μ :=
              lintegral_const_mul (w c * f z1 c) (hgmeas c)
          _ ≤ (w c * f z1 c) * B :=
              mul_le_mul_of_nonneg_left (hgB c) zero_le
    _ ≤ ∫⁻ c, (w c * B) * A ∂μ := by
        refine lintegral_mono fun c => ?_
        calc ∫⁻ z1, (w c * f z1 c) * B ∂μ
            = (w c * B) * ∫⁻ z1, f z1 c ∂μ := by
              have h2 : (fun z1 => (w c * f z1 c) * B) =
                  fun z1 => (w c * B) * f z1 c := by funext z1; ring
              rw [h2, lintegral_const_mul (w c * B) (hfmeas c)]
          _ ≤ (w c * B) * A := mul_le_mul_of_nonneg_left (hfA c) zero_le
    _ ≤ ∫⁻ c, (A * B) * w c ∂μ := by
        refine lintegral_mono fun c => ?_
        exact le_of_eq (by ac_rfl)
    _ = (A * B) * ∫⁻ c, w c ∂μ := lintegral_const_mul (A * B) hw
    _ ≤ (A * B) * C := mul_le_mul_of_nonneg_left hwint zero_le
    _ = C * A * B := by ac_rfl

lemma star3_iterated_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    (w : Phase → ℝ≥0∞) (f g h : Phase → Phase → ℝ≥0∞)
    (hw : Measurable w)
    (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    (hh : Measurable (Function.uncurry h))
    {A B D C : ℝ≥0∞}
    (hwint : ∫⁻ c : Phase, w c ∂μ ≤ C)
    (hfA : ∀ c : Phase, ∫⁻ z : Phase, f z c ∂μ ≤ A)
    (hgB : ∀ c : Phase, ∫⁻ z : Phase, g z c ∂μ ≤ B)
    (hhD : ∀ c : Phase, ∫⁻ z : Phase, h z c ∂μ ≤ D) :
    ∫⁻ c : Phase, ∫⁻ z1 : Phase, ∫⁻ z2 : Phase, ∫⁻ z3 : Phase,
      w c * f z1 c * g z2 c * h z3 c ∂μ ∂μ ∂μ ∂μ ≤ C * A * B * D := by
  have hfmeas : ∀ c, Measurable (fun z => f z c) := fun c =>
    hf.comp (measurable_id.prodMk measurable_const)
  have hgmeas : ∀ c, Measurable (fun z => g z c) := fun c =>
    hg.comp (measurable_id.prodMk measurable_const)
  have hhmeas : ∀ c, Measurable (fun z => h z c) := fun c =>
    hh.comp (measurable_id.prodMk measurable_const)
  have hstep : ∀ c z1 z2,
      ∫⁻ z3, w c * f z1 c * g z2 c * h z3 c ∂μ ≤
        (w c * f z1 c * g z2 c) * D := by
    intro c z1 z2
    rw [lintegral_const_mul _ (hhmeas c)]
    exact mul_le_mul_of_nonneg_left (hhD c) zero_le
  calc ∫⁻ c, ∫⁻ z1, ∫⁻ z2, ∫⁻ z3,
        w c * f z1 c * g z2 c * h z3 c ∂μ ∂μ ∂μ ∂μ
      ≤ ∫⁻ c, ∫⁻ z1, ∫⁻ z2, (w c * f z1 c * g z2 c) * D ∂μ ∂μ ∂μ := by
        refine lintegral_mono fun c => lintegral_mono fun z1 => lintegral_mono fun z2 => ?_
        exact hstep c z1 z2
    _ ≤ ∫⁻ c, ∫⁻ z1, ((w c * f z1 c) * D) * B ∂μ ∂μ := by
        refine lintegral_mono fun c => lintegral_mono fun z1 => ?_
        have h2 : (fun z2 => (w c * f z1 c * g z2 c) * D) =
            fun z2 => ((w c * f z1 c) * D) * g z2 c := by funext z2; ring
        rw [h2, lintegral_const_mul _ (hgmeas c)]
        exact mul_le_mul_of_nonneg_left (hgB c) zero_le
    _ ≤ ∫⁻ c, ((w c * D) * B) * A ∂μ := by
        refine lintegral_mono fun c => ?_
        have h2 : (fun z1 => ((w c * f z1 c) * D) * B) =
            fun z1 => ((w c * D) * B) * f z1 c := by funext z1; ring
        rw [h2, lintegral_const_mul _ (hfmeas c)]
        exact mul_le_mul_of_nonneg_left (hfA c) zero_le
    _ ≤ ∫⁻ c, (A * B * D) * w c ∂μ := by
        refine lintegral_mono fun c => ?_
        exact le_of_eq (by ac_rfl)
    _ = (A * B * D) * ∫⁻ c, w c ∂μ := lintegral_const_mul _ hw
    _ ≤ (A * B * D) * C := mul_le_mul_of_nonneg_left hwint zero_le
    _ = C * A * B * D := by ac_rfl

lemma chain4_iterated_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    (f g k : Phase → Phase → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    (hk : Measurable (Function.uncurry k))
    {A B C : ℝ≥0∞}
    (hfA : ∀ x0 : Phase, ∫⁻ x1 : Phase, f x0 x1 ∂μ ≤ A)
    (hgB : ∀ x1 : Phase, ∫⁻ x2 : Phase, g x1 x2 ∂μ ≤ B)
    (hkC : ∀ x2 : Phase, ∫⁻ x3 : Phase, k x2 x3 ∂μ ≤ C) :
    ∫⁻ x0 : Phase, ∫⁻ x1 : Phase, ∫⁻ x2 : Phase, ∫⁻ x3 : Phase,
      f x0 x1 * g x1 x2 * k x2 x3 ∂μ ∂μ ∂μ ∂μ ≤ A * B * C := by
  have hfmeas : ∀ x0, Measurable (fun z => f x0 z) := fun x0 =>
    hf.comp (measurable_const.prodMk measurable_id)
  have hgmeas : ∀ x1, Measurable (fun z => g x1 z) := fun x1 =>
    hg.comp (measurable_const.prodMk measurable_id)
  have hkmeas : ∀ x2, Measurable (fun z => k x2 z) := fun x2 =>
    hk.comp (measurable_const.prodMk measurable_id)
  calc ∫⁻ x0, ∫⁻ x1, ∫⁻ x2, ∫⁻ x3, f x0 x1 * g x1 x2 * k x2 x3 ∂μ ∂μ ∂μ ∂μ
      ≤ ∫⁻ x0, ∫⁻ x1, ∫⁻ x2, (f x0 x1 * g x1 x2) * C ∂μ ∂μ ∂μ := by
        refine lintegral_mono fun x0 => lintegral_mono fun x1 => lintegral_mono fun x2 => ?_
        rw [lintegral_const_mul _ (hkmeas x2)]
        exact mul_le_mul_of_nonneg_left (hkC x2) zero_le
    _ ≤ ∫⁻ x0, ∫⁻ x1, (f x0 x1 * C) * B ∂μ ∂μ := by
        refine lintegral_mono fun x0 => lintegral_mono fun x1 => ?_
        have h2 : (fun x2 => (f x0 x1 * g x1 x2) * C) =
            fun x2 => (f x0 x1 * C) * g x1 x2 := by funext x2; ring
        rw [h2, lintegral_const_mul _ (hgmeas x1)]
        exact mul_le_mul_of_nonneg_left (hgB x1) zero_le
    _ ≤ ∫⁻ x0, (A * (B * C)) ∂μ := by
        refine lintegral_mono fun x0 => ?_
        have h2 : (fun x1 => (f x0 x1 * C) * B) =
            fun x1 => (C * B) * f x0 x1 := by funext x1; ring
        rw [h2, lintegral_const_mul _ (hfmeas x0)]
        have hle : (C * B) * ∫⁻ x1, f x0 x1 ∂μ ≤ (C * B) * A :=
          mul_le_mul_of_nonneg_left (hfA x0) zero_le
        calc (C * B) * ∫⁻ x1, f x0 x1 ∂μ ≤ (C * B) * A := hle
          _ = A * (B * C) := by ac_rfl
    _ = (A * (B * C)) * μ Set.univ := by
        rw [lintegral_const]
    _ = A * B * C := by
        rw [measure_univ, mul_one]
        ac_rfl



end RieszChaos.ProofsB.S10.R1

module
public import RepulsiveChaos.Stress.Pressure.Defs

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

/-- Rows always omit the anchor itself. -/
noncomputable def pressureRow {n : ℕ} (a : StressPaths n) (g : ℝ → ℝ → ℝ)
    (t : ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), g (relR a t i j) ‖relV a t i j‖

def PressureRowAdmissible {n : ℕ} (s : ℝ) (f : ℝ → Fin n → ℝ) : Prop :=
  (∀ i, AEMeasurable (fun t => f t i) (volume.restrict (Icc 0 s))) ∧
  ∃ A : ℝ, 0 ≤ A ∧ ∀ t i, 0 ≤ f t i ∧ f t i ≤ A

noncomputable def pressureRowCross {n : ℕ} (s : ℝ) (f g : ℝ → Fin n → ℝ) : ℝ :=
  ∫ t in Icc 0 s, ∑ i, f t i*g t i

noncomputable def pressureRowEnergy {n : ℕ} (s : ℝ) (f : ℝ → Fin n → ℝ) : ℝ :=
  pressureRowCross s f f

theorem pressure_row_admissible {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T)
    (g : ℝ → ℝ → ℝ) (hg : Measurable (fun z : ℝ × ℝ => g z.1 z.2))
    (A : ℝ) (hA : 0 ≤ A) (hgb : ∀ r v, 0 ≤ g r v ∧ g r v ≤ A) :
    PressureRowAdmissible s (pressureRow a g) := by
  let cl (t : ℝ) := max 0 (min t s)
  have hc : Continuous cl := by unfold cl; fun_prop
  have hm t : cl t ∈ Icc 0 p.T :=
    ⟨le_max_left _ _,max_le (by linarith [hs.2, hs.1]) ((min_le_right _ _).trans hs.2)⟩
  have hx i := (ha.continuous_x i).comp_continuous hc hm
  have hv i := (ha.continuous_v i).comp_continuous hc hm
  constructor
  · intro i
    have hf : Measurable (fun t => pressureRow a g (cl t) i) := by
      unfold pressureRow
      apply Finset.measurable_sum
      intro j _
      have hr : Continuous (fun t => relR a (cl t) i j) := ((hx i).sub (hx j)).norm
      have hV : Continuous (fun t => ‖relV a (cl t) i j‖) := ((hv i).sub (hv j)).norm
      exact hg.comp (hr.measurable.prodMk hV.measurable)
    apply hf.aemeasurable.congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=s))] with t ht
    rw [show cl t = t by unfold cl; rw [min_eq_left ht.2,max_eq_right ht.1]]
  · refine ⟨(n:ℝ)*A,by positivity,?_⟩
    intro t i
    unfold pressureRow
    refine ⟨Finset.sum_nonneg fun j _ => (hgb _ _).1,?_⟩
    calc
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≠ j), A :=
        Finset.sum_le_sum fun j _ => (hgb _ _).2
      _ ≤ ∑ j : Fin n, A :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp [hA])
      _ = _ := by simp

theorem pressure_row_admissible_add {n : ℕ} {s : ℝ} {f g : ℝ → Fin n → ℝ}
    (hf : PressureRowAdmissible s f) (hg : PressureRowAdmissible s g) :
    PressureRowAdmissible s (fun t i => f t i+g t i) := by
  obtain ⟨A,hA,hfb⟩ := hf.2
  obtain ⟨B,hB,hgb⟩ := hg.2
  exact ⟨fun i => (hf.1 i).add (hg.1 i),A+B,by positivity,fun t i =>
    ⟨add_nonneg (hfb t i).1 (hgb t i).1,add_le_add (hfb t i).2 (hgb t i).2⟩⟩

theorem pressure_row_admissible_mul_const {n : ℕ} {s : ℝ} {f : ℝ → Fin n → ℝ}
    (hf : PressureRowAdmissible s f) (c : ℝ) (hc : 0 ≤ c) :
    PressureRowAdmissible s (fun t i => c*f t i) := by
  obtain ⟨A,hA,hfb⟩ := hf.2
  exact ⟨fun i => aemeasurable_const.mul (hf.1 i),c*A,by positivity,fun t i =>
    ⟨mul_nonneg hc (hfb t i).1,mul_le_mul_of_nonneg_left (hfb t i).2 hc⟩⟩

theorem pressure_row_admissible_sum {n : ℕ} {ι : Type*} (L : Finset ι) (s : ℝ)
    (f : ι → ℝ → Fin n → ℝ) (hf : ∀ j ∈ L, PressureRowAdmissible s (f j)) :
    PressureRowAdmissible s (fun t i => ∑ j ∈ L, f j t i) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => by simp,0,le_rfl,fun _ _ => by simp⟩
  | @insert j L hj ih =>
    simp only [Finset.sum_insert hj]
    exact pressure_row_admissible_add (hf j (Finset.mem_insert_self _ _))
      (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))

theorem pressure_row_cross_integrable {n : ℕ} {s : ℝ} {f g : ℝ → Fin n → ℝ}
    (hf : PressureRowAdmissible s f) (hg : PressureRowAdmissible s g) :
    IntegrableOn (fun t => ∑ i, f t i*g t i) (Icc 0 s) := by
  obtain ⟨A,hA,hfb⟩ := hf.2
  obtain ⟨B,hB,hgb⟩ := hg.2
  apply integrable_finsetSum
  intro i _
  apply (integrableOn_const (C:=A*B) isCompact_Icc.measure_ne_top).mono'
    ((hf.1 i).mul (hg.1 i)).aestronglyMeasurable
  filter_upwards with t
  change ‖f t i*g t i‖ ≤ A*B
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hfb t i).1 (hgb t i).1)]
  exact mul_le_mul (hfb t i).2 (hgb t i).2 (hgb t i).1 hA

theorem pressure_row_cross_mono {n : ℕ} {s : ℝ} {f g f' g' : ℝ → Fin n → ℝ}
    (hf : PressureRowAdmissible s f) (hg : PressureRowAdmissible s g)
    (hf' : PressureRowAdmissible s f') (hg' : PressureRowAdmissible s g')
    (h₁ : ∀ t ∈ Icc 0 s, ∀ i, f t i ≤ f' t i)
    (h₂ : ∀ t ∈ Icc 0 s, ∀ i, g t i ≤ g' t i) :
    pressureRowCross s f g ≤ pressureRowCross s f' g' := by
  unfold pressureRowCross
  apply integral_mono_ae (pressure_row_cross_integrable hf hg) (pressure_row_cross_integrable hf' hg')
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=s))] with t ht
  exact Finset.sum_le_sum fun i _ => mul_le_mul (h₁ t ht i) (h₂ t ht i)
    (hg.2.choose_spec.2 t i).1 (hf'.2.choose_spec.2 t i).1

theorem pressure_row_cross_add_left {n : ℕ} {s : ℝ} {f g h : ℝ → Fin n → ℝ}
    (hf : PressureRowAdmissible s f) (hg : PressureRowAdmissible s g) (hh : PressureRowAdmissible s h) :
    pressureRowCross s (fun t i => f t i+g t i) h =
      pressureRowCross s f h + pressureRowCross s g h := by
  unfold pressureRowCross
  simp_rw [add_mul,Finset.sum_add_distrib]
  exact integral_add (pressure_row_cross_integrable hf hh) (pressure_row_cross_integrable hg hh)

theorem pressure_row_cross_symm {n : ℕ} (s : ℝ) (f g : ℝ → Fin n → ℝ) :
    pressureRowCross s f g = pressureRowCross s g f := by
  unfold pressureRowCross
  simp_rw [mul_comm]

theorem pressure_row_cross_scale {n : ℕ} (s : ℝ) (f g : ℝ → Fin n → ℝ) (c : ℝ) :
    pressureRowCross s (fun t i => c*f t i) g = c*pressureRowCross s f g := by
  unfold pressureRowCross
  simp_rw [mul_assoc,← Finset.mul_sum]
  exact integral_const_mul _ _

/-- A positive-parameter Cauchy bound; avoids dividing by a possibly zero energy. -/
theorem pressure_row_cross_bound {n : ℕ} {s : ℝ} {f g : ℝ → Fin n → ℝ}
    (hf : PressureRowAdmissible s f) (hg : PressureRowAdmissible s g)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hfe : pressureRowEnergy s f ≤ A^2) (hge : pressureRowEnergy s g ≤ B^2) :
    pressureRowCross s f g ≤ A*B := by
  have hfi := pressure_row_cross_integrable hf hf
  have hgi := pressure_row_cross_integrable hg hg
  have hfgi := pressure_row_cross_integrable hf hg
  have hi : IntegrableOn (fun t => B^2*(∑ i, f t i*f t i) + A^2*(∑ i, g t i*g t i)) (Icc 0 s) :=
    (hfi.const_mul _).add (hgi.const_mul _)
  have hmono := integral_mono (hfgi.const_mul (2*A*B)) hi (fun t => by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (B*f t i-A*g t i)])
  rw [integral_const_mul,integral_add (hfi.const_mul _) (hgi.const_mul _),integral_const_mul,integral_const_mul] at hmono
  change 2*A*B*pressureRowCross s f g ≤ B^2*pressureRowEnergy s f+A^2*pressureRowEnergy s g at hmono
  have hh : 2*A*B*pressureRowCross s f g ≤ 2*A*B*(A*B) := by
    calc
      _ ≤ _ := hmono
      _ ≤ B^2*A^2+A^2*B^2 := add_le_add
        (mul_le_mul_of_nonneg_left hfe (sq_nonneg _)) (mul_le_mul_of_nonneg_left hge (sq_nonneg _))
      _ = _ := by ring
  exact le_of_mul_le_mul_left hh (by positivity)

theorem pressure_row_cross_sum_left {n : ℕ} {ι : Type*} (L : Finset ι) (s : ℝ)
    (f : ι → ℝ → Fin n → ℝ) (g : ℝ → Fin n → ℝ)
    (hf : ∀ j ∈ L, PressureRowAdmissible s (f j)) (hg : PressureRowAdmissible s g) :
    pressureRowCross s (fun t i => ∑ j ∈ L, f j t i) g =
      ∑ j ∈ L, pressureRowCross s (f j) g := by
  classical
  induction L using Finset.induction_on with
  | empty => simp [pressureRowCross]
  | @insert j L hj ih =>
    simp only [Finset.sum_insert hj]
    rw [pressure_row_cross_add_left (hf j (Finset.mem_insert_self _ _))
      (pressure_row_admissible_sum L s f (fun k hk => hf k (Finset.mem_insert_of_mem hk))) hg,
      ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))]

theorem pressure_row_energy_sum_bound {n : ℕ} {ι : Type*} (L : Finset ι) (s : ℝ)
    (f : ι → ℝ → Fin n → ℝ) (A : ι → ℝ)
    (hf : ∀ j ∈ L, PressureRowAdmissible s (f j)) (hA : ∀ j ∈ L, 0 < A j)
    (hE : ∀ j ∈ L, pressureRowEnergy s (f j) ≤ (A j)^2) :
    pressureRowEnergy s (fun t i => ∑ j ∈ L, f j t i) ≤ (∑ j ∈ L, A j)^2 := by
  have hsum := pressure_row_admissible_sum L s f hf
  unfold pressureRowEnergy
  rw [pressure_row_cross_sum_left L s f _ hf hsum,pow_two,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [pressure_row_cross_symm,pressure_row_cross_sum_left L s f _ hf (hf j hj),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  have h := pressure_row_cross_bound (hf k hk) (hf j hj) (A k) (A j) (hA k hk) (hA j hj) (hE k hk) (hE j hj)
  simpa only [mul_comm] using h

theorem pressure_row_energy_scale {n : ℕ} (s : ℝ) (f : ℝ → Fin n → ℝ) (c : ℝ) :
    pressureRowEnergy s (fun t i => c*f t i) = c^2*pressureRowEnergy s f := by
  unfold pressureRowEnergy
  rw [pressure_row_cross_scale,pressure_row_cross_symm s f (fun t i => c*f t i),
    pressure_row_cross_scale]
  ring

end RepulsiveChaos

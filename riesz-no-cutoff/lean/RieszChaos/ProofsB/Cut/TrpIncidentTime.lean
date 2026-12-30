module

public import RieszChaos.ProofsB.Cut.TrpSixComplete

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped BigOperators

private theorem cut_triple_sign_time_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {r : ℕ} {h C : ℝ} (hh : 0 ≤ h) (F : Fin r → ℝ → X → ℝ)
    (w : Fin r → ℝ → ℝ) (hw : ∀ i, ∀ t ∈ Icc 0 h, |w i t| ≤ 1)
    (hi : Integrable (fun q : X × (Fin r → ℝ) => ∏ i, w i (q.2 i) * F i (q.2 i) q.1)
      (μ.prod (cut_timeLaw h r)))
    (hs : ∀ᵐ u : Fin r → ℝ ∂cut_timeLaw h r, |∫ x, ∏ i, F i (u i) x ∂μ| ≤ C) :
    Integrable (fun x => ∏ i, ∫ t in Ioc 0 h, w i t * F i t x) μ ∧
      |∫ x, (∏ i, ∫ t in Ioc 0 h, w i t * F i t x) ∂μ| ≤ C * h^r := by
  let ν := cut_timeLaw h r
  let : IsFiniteMeasure ν := by unfold ν cut_timeLaw; infer_instance
  let G := fun x (u : Fin r → ℝ) => ∏ i, w i (u i) * F i (u i) x
  have he (x : X) : (∏ i, ∫ t in Ioc 0 h, w i t * F i t x) = ∫ u, G x u ∂ν :=
    (integral_fintype_prod_eq_prod (E := fun _ : Fin r => ℝ)
      (μ := fun _ => volume.restrict (Ioc (0:ℝ) h)) (fun i t => w i t * F i t x)).symm
  have hg : Integrable (Function.uncurry G) (μ.prod ν) := hi
  simp_rw [he]
  refine ⟨hg.integral_prod_left, ?_⟩
  rw [integral_integral_swap hg, ← cut_timeLaw_mass hh r, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [cut_timeLaw_ae h r, hs] with u hu hsu
  have hw' : |∏ i, w i (u i)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hw i _ (hu i))
  simp only [G, Finset.prod_mul_distrib, integral_const_mul, Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw').trans hsu

/-- Move a uniform bound at two offsets through the bounded time weights.
The repeated-visit square controls joint time integrability for any overlap. -/
theorem cut_triple_incident_time (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) (hmh : 20 * signm D.row N ≤ signH D.row N)
    (hE : ∀ i j : Fin N, i ≠ j →
      Integrable (fun Z => (∫ t in (0 : ℝ)..signH D.row N, |cut_raw D n N s i j t Z|)^2)
        (productLaw (D.F N) s N))
    (a b : CutTripleIndex N) (β : ℝ → ℝ) (hβ : Measurable β) (hβb : ∀ t, |β t| ≤ 1)
    (Θ : Phase → Phase → ℝ) (hΘ : Measurable (Function.uncurry Θ))
    (hΘb : ∀ z w, |Θ z w| ≤ switchS D.row N z w) {B : ℝ} (hB : 0 ≤ B)
    (H : ∀ u ∈ Icc (20 * signm D.row N) (signH D.row N),
        ∀ v ∈ Icc (20 * signm D.row N) (signH D.row N),
        Integrable (fun Z => |cut_raw D n N s a.i a.j u Z| * |cut_raw D n N s b.i b.j v Z|)
          (productLaw (D.F N) s N) →
        |∫ Z, cut_triple_value D n N s Θ a u Z * cut_triple_value D n N s Θ b v Z
          ∂productLaw (D.F N) s N| ≤ B) :
    let μ := productLaw (D.F N) s N
    let X := fun Z => cut_triple_piece D n N s β Θ a Z * cut_triple_piece D n N s β Θ b Z
    Integrable X μ ∧ |∫ Z, X Z ∂μ| ≤ B * signH D.row N ^ 2 := by
  let μ := productLaw (D.F N) s N
  let : SFinite μ := by unfold μ productLaw productMeasure; infer_instance
  let c : Fin 2 → CutTripleIndex N := ![a,b]
  let L := fun (e : Fin 2) => cut_raw D n N s (c e).i (c e).j
  let A := fun (e : Fin 2) (Z : Config N) => Θ (Z (c e).i) (Z (c e).k)
  have hAm (e : Fin 2) : Measurable (A e) := by
    have hm : Measurable (fun Z : Config N => (Z (c e).i, Z (c e).k)) :=
      (measurable_pi_apply (c e).i).prodMk (measurable_pi_apply (c e).k)
    simpa only [A, Function.comp_def, Function.uncurry_def] using hΘ.comp hm
  have hJ := cut_triple_joint (h := signH D.row N) (μ := μ) L
    (cut_triple_weight D.row N β) A
    (fun e => cut_triple_raw_measurable D n N s hN (cut_triple_symbol_continuous D N hN).measurable _ _)
    (hβ.indicator measurableSet_Ioi)
    hAm
  have hw (t : ℝ) : |cut_triple_weight D.row N β t| ≤ 1 := by
    by_cases ht : t ∈ Ioi (20 * signm D.row N)
    · simpa [cut_triple_weight, ht] using hβb t
    · simp [cut_triple_weight, ht]
  have hA (e : Fin 2) (Z : Config N) : |A e Z| ≤ 1 :=
    (hΘb _ _).trans (by unfold switchS; split_ifs <;> norm_num)
  have hh : 0 ≤ signH D.row N := (lengthScale_pos D.row.h hN).le
  have hsct (e : Fin 2) (Z : Config N) :
      Integrable (fun t => |L e t Z|) (volume.restrict (Ioc 0 (signH D.row N))) := by
    have hc := (cut_triple_raw_continuousOn D n N hN s hs _ _ (c e).hij Z (cut_triple_symbol_continuous D N hN)).abs
    have hi : IntervalIntegrable (fun t => |L e t Z|) volume 0 (signH D.row N) :=
      ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hh] using hc)
    exact hi.1
  have hsq (e : Fin 2) :
      Integrable (fun Z => (∫ t in Ioc 0 (signH D.row N), |L e t Z|)^2) μ := by
    have he := (hE _ _ (c e).hij)
    simpa only [L, μ, intervalIntegral.integral_of_le hh] using he
  have hi := hJ hw hA hsct hsq
  let F : Fin 2 → ℝ → Config N → ℝ :=
    fun e t Z => (Ioi (20 * signm D.row N)).indicator (fun t => cut_triple_value D n N s Θ (c e) t Z) t
  let h := signH D.row N
  let w := cut_triple_weight D.row N β
  have hweighted (e : Fin 2) (t : ℝ) (Z : Config N) :
      β t * F e t Z = w t * cut_triple_value D n N s Θ (c e) t Z := by
    by_cases ht : t ∈ Ioi (20 * signm D.row N) <;> simp [F, w, cut_triple_weight, ht]
  have hinput : Integrable (fun q : Config N × (Fin 2 → ℝ) =>
      ∏ e, β (q.2 e) * F e (q.2 e) q.1) (μ.prod (cut_timeLaw h 2)) := by
    simp only [hweighted]
    exact hi
  let : IsFiniteMeasure (cut_timeLaw h 2) := by unfold cut_timeLaw; infer_instance
  have hraw : Integrable (fun q : Config N × (Fin 2 → ℝ) =>
      ∏ e, L e (q.2 e) q.1) (μ.prod (cut_timeLaw h 2)) := by
    simpa using cut_triple_joint (μ := μ) (h := h) L (fun _ => 1) (fun _ _ => 1)
      (fun e => cut_triple_raw_measurable D n N s hN (cut_triple_symbol_continuous D N hN).measurable _ _)
      measurable_const (fun _ => measurable_const) (by simp) (by simp) hsct hsq
  have hf : ∀ᵐ t ∂cut_timeLaw h 2, |∫ Z, ∏ e, F e (t e) Z ∂μ| ≤ B := by
    filter_upwards [cut_timeLaw_ae h 2, hraw.prod_left_ae] with t ht hti
    have hi' : Integrable (fun Z => |L 0 (t 0) Z| * |L 1 (t 1) Z|) μ := by
      simpa only [Fin.prod_univ_two, Real.norm_eq_abs, abs_mul] using hti.norm
    by_cases h₀ : t 0 ∈ Ioi (20 * signm D.row N)
    · by_cases h₁ : t 1 ∈ Ioi (20 * signm D.row N)
      · simpa [F, c, Fin.prod_univ_two, h₀, h₁] using
          H (t 0) ⟨h₀.le, (ht 0).2⟩ (t 1) ⟨h₁.le, (ht 1).2⟩ hi'
      · simpa [F, Fin.prod_univ_two, h₁] using hB
    · simpa [F, Fin.prod_univ_two, h₀] using hB
  obtain ⟨hint, hb⟩  := cut_triple_sign_time_ae (μ := μ) hh F (fun _ => β)
    (fun _ t _ => hβb t) hinput hf
  have hm₀ : 0 ≤ signm D.row N := (lengthScale_pos D.row.m hN).le
  have hpiece (c : CutTripleIndex N) (Z : Config N) :
      (∫ t in Ioc 0 h, w t * cut_triple_value D n N s Θ c t Z) =
      cut_triple_piece D n N s β Θ c Z := by
    unfold cut_triple_piece
    rw [intervalIntegral.integral_of_le hmh]
    have he' : (fun t => w t * cut_triple_value D n N s Θ c t Z) =
        (Ioi (20 * signm D.row N)).indicator
          (fun t => β t * cut_triple_value D n N s Θ c t Z) := by
      funext t
      by_cases ht : t ∈ Ioi (20 * signm D.row N) <;> simp [w, cut_triple_weight, ht]
    have hinterval : Ioc 0 h ∩ Ioi (20 * signm D.row N) =
        Ioc (20 * signm D.row N) h := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
      constructor
      · exact fun ht => ⟨ht.2, ht.1.2⟩
      · exact fun ht => ⟨⟨lt_of_le_of_lt (mul_nonneg (by norm_num) hm₀) ht.1, ht.2⟩, ht.1⟩
    rw [he', setIntegral_indicator measurableSet_Ioi, hinterval]
  simp only [Fin.prod_univ_two, hweighted, c, Matrix.cons_val_zero, Matrix.cons_val_one,
    ] at hint hb
  dsimp only [h] at hpiece
  exact ⟨by simpa [hpiece] using hint, by simpa [hpiece] using hb⟩

end RieszChaos.ProofsB

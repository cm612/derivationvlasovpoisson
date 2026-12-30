module

public import RieszChaos.ProofsB.Cut.TreeBlockCode
public import RieszChaos.ProofsB.Cut.TreeImpulseTail
public import RieszChaos.ProofsB.Cut.TreeProductIntegrable

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory Finset

/-- Per-assignment forest bound at the exact number of sampled labels.
The common mark slot is included in the label encoding. -/
def cut_tree_assignment_bound (D : CutTrial) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ η > 0, ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
  ∀ s ∈ Icc 0 D.T, ∀ (ι : Type) [Fintype ι]
  (A : ι ↪ CutTreeBlock N) (hA : ∀ a b, (A a).k.isSome = (A b).k.isSome),
  ∀ f : Fin 32 → (Fin N × ι × ι),
  (∀ t, (f t).1 ∈ cut_tree_block_marks (A (f t).2.1) ∧
    (f t).1 ∈ cut_tree_block_marks (A (f t).2.2)) →
  let B := fun t : Fin 32 × Bool => A (if t.2 then (f t.1).2.1 else (f t.1).2.2)
  (∫ Z in cut_tri_good_marks D s N δ, ∏ t, cut_tree_block_impulse D n N s (B t) Z
    ∂productLaw (D.F N) s N) ≤ C * (N:ℝ)^
      (η-192/100-((Finset.univ.image (cut_tree_incident_code A hA f)).card:ℝ))

set_option maxHeartbeats 520000 in
theorem cut_tree_block_impulse_meas (D : CutTrial) (n N : ℕ) (s : ℝ) (hN : 1 ≤ N)
    (a : CutTreeBlock N) : Measurable (cut_tree_block_impulse D n N s a) := by
  let h := signH D.row N
  have hmeas := (cut_triple_raw_measurable D n N s hN
    (cut_triple_symbol_continuous D N hN).measurable a.i a.j).abs
  have heq : cut_triple_abs_visit D n N s a.i a.j =
      fun Z => ∫ u in Ioc 0 h, |cut_raw D n N s a.i a.j u Z| :=
    funext fun _ => intervalIntegral.integral_of_le (signH_pos D.row hN).le
  have hm0 : Measurable (cut_triple_abs_visit D n N s a.i a.j) := by
    rw [heq]
    exact (hmeas.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 h))).measurable
  have hms : Measurable (fun Z : Config N => a.k.elim (1:ℝ) (fun k => switchS D.row N (Z a.i) (Z k))) := by
    cases a.k with
    | none => exact measurable_const
    | some k =>
      have Hm : Measurable (fun Z : Config N => ((Z a.i,Z k) : Phase × Phase)) :=
        (measurable_pi_apply a.i).prodMk (measurable_pi_apply k)
      change Measurable ((fun q : Phase × Phase => switchS D.row N q.1 q.2) ∘ (fun Z : Config N => (Z a.i,Z k)))
      exact (measurable_switchS D.row hN).comp Hm
  unfold cut_tree_block_impulse
  exact ((measurable_const (a := (N:ℝ)⁻¹)).mul hm0).mul hms

set_option maxHeartbeats 750000 in
/-- Sum the per-assignment estimates, including the exceptional law,
for the pure and linear E7 incident moments. -/
theorem cut_tree_row_of_assignments (D : CutTrial) (hD : cut_forest_ordinary D)
    (H : cut_tree_assignment_bound D) : cut_tree_incident_row_at D := by
  unfold cut_tree_incident_row_at cut_uniform
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n H hn
  intro η hη
  obtain ⟨δ,hδ,C,hC,H⟩ := H η hη
  obtain ⟨B,hB,HT⟩ := cut_tree_impulse_tail D hD hδ 32 226
  let K := (64:ℝ)^64*B
  let slots := Fin 32 × (Unit ⊕ (Bool × Fin 3))
  refine ⟨(Fintype.card (slots → slots → Bool):ℝ)*(C+K),by dsimp [K]; positivity,?_⟩
  filter_upwards [H,HT,eventually_ge_atTop (1:ℕ)] with N H HT hN
  intro s hs ι _ A hA p hp hp' J
  let μ := productLaw (D.F N) s N
  let G := cut_tri_good_marks D s N δ
  have hg : MeasurableSet G := cut_tri_good_marks_measurable D (cut_forest_base hD).1 s hs N δ
  let mark := fun a => cut_tree_block_marks (A a)
  let code := cut_tree_incident_code (r := 32) A hA
  let F := fun (f : Fin 32 → (Fin N × ι × ι)) Z =>
    ∏ t, cut_tree_incident_slot (fun a => p a Z) mark (f t)
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hbN : (N:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  have hP (a : CutTreeBlock N) (Z : Config N) : 0 ≤ cut_triple_abs_visit D n N s a.i a.j Z :=
    intervalIntegral.integral_nonneg (signH_pos D.row hN).le (fun _ _ => abs_nonneg _)
  have hterm (a : CutTreeBlock N) (Z : Config N) :
      0 ≤ cut_tree_block_impulse D n N s a Z ∧
      cut_tree_block_impulse D n N s a Z ≤ cut_triple_abs_visit D n N s a.i a.j Z := by
    have hs' : 0 ≤ a.k.elim (1:ℝ) (fun k => switchS D.row N (Z a.i) (Z k)) ∧
        a.k.elim (1:ℝ) (fun k => switchS D.row N (Z a.i) (Z k)) ≤ 1 := by
      cases a.k
      · exact ⟨zero_le_one,le_rfl⟩
      · exact cut_triple_switch_le_one D.row N _ _
    unfold cut_tree_block_impulse
    exact ⟨mul_nonneg (mul_nonneg (by positivity) (hP a Z)) hs'.1,
      (mul_le_of_le_one_right (mul_nonneg (by positivity) (hP a Z)) hs'.2).trans
        (mul_le_of_le_one_left (hP a Z) hbN)⟩
  have hslot (Z : Config N) (q : Fin N × ι × ι) :
      0 ≤ cut_tree_incident_slot (fun a => p a Z) mark q ∧
      cut_tree_incident_slot (fun a => p a Z) mark q ≤
        cut_tree_block_impulse D n N s (A q.2.1) Z *
          cut_tree_block_impulse D n N s (A q.2.2) Z := by
    unfold cut_tree_incident_slot
    have h₁ : 0 ≤ (if q.1 ∈ mark q.2.1 then |p q.2.1 Z| else 0) ∧
        (if q.1 ∈ mark q.2.1 then |p q.2.1 Z| else 0) ≤ cut_tree_block_impulse D n N s (A q.2.1) Z := by
      split
      · exact ⟨abs_nonneg _,hp' _ _⟩
      · exact ⟨le_rfl,(hterm _ _).1⟩
    have h₂ : 0 ≤ (if q.1 ∈ mark q.2.2 then |p q.2.2 Z| else 0) ∧
        (if q.1 ∈ mark q.2.2 then |p q.2.2 Z| else 0) ≤ cut_tree_block_impulse D n N s (A q.2.2) Z := by
      split
      · exact ⟨abs_nonneg _,hp' _ _⟩
      · exact ⟨le_rfl,(hterm _ _).1⟩
    exact ⟨mul_nonneg h₁.1 h₂.1,mul_le_mul h₁.2 h₂.2 h₂.1 (hterm _ _).1⟩
  have haux (f : Fin 32 → (Fin N × ι × ι)) :
      let b := fun t : Fin 32 × Bool => A (if t.2 then (f t.1).2.1 else (f t.1).2.2)
      let P := fun t Z => cut_triple_abs_visit D n N s (b t).i (b t).j Z
      Integrable (fun Z => ∏ t, P t Z) μ ∧
        (∫ Z in Gᶜ, ∏ t, P t Z ∂μ) ≤ K*(N:ℝ)^(-226:ℝ) := by
    intro b P
    have hm (t) : Measurable (P t) := by
      let h := signH D.row N
      have H' := (cut_triple_raw_measurable D n N s hN
        (cut_triple_symbol_continuous D N hN).measurable (b t).i (b t).j).abs
      have he : P t = fun Z => ∫ u in Ioc 0 h, |cut_raw D n N s (b t).i (b t).j u Z| :=
        funext fun _ => intervalIntegral.integral_of_le (signH_pos D.row hN).le
      rw [he]
      exact (H'.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 h))).measurable
    have hc : Fintype.card (Fin 32 × Bool) = 64 := by simp
    have HI (t) := HT s hs n hn (b t).i (b t).j (b t).pred_ne
    have hi (t) : Integrable (fun Z => P t Z ^ Fintype.card (Fin 32 × Bool)) μ := by
      rw [hc]
      exact (HI t).1
    refine ⟨cut_tree_product_integrable P hm (fun t Z => hP (b t) Z) hi,?_⟩
    have ht (t) : (∫ Z in Gᶜ, P t Z ^ Fintype.card (Fin 32 × Bool) ∂μ) ≤ B*(N:ℝ)^(-226:ℝ) := by
      rw [hc]
      exact (HI t).2
    simpa only [hc,Nat.cast_ofNat,K,mul_assoc] using cut_tree_product_tail P
      (fun t Z => hP (b t) Z) (fun t => (hi t).integrableOn) ht
  have hle (f : Fin 32 → (Fin N × ι × ι)) (Z : Config N) :
      0 ≤ F f Z ∧ F f Z ≤ ∏ t : Fin 32 × Bool, cut_tree_block_impulse D n N s
        (A (if t.2 then (f t.1).2.1 else (f t.1).2.2)) Z := by
    refine ⟨prod_nonneg (fun t _ => (hslot Z (f t)).1),?_⟩
    rw [Fintype.prod_prod_type]
    simp_rw [Fintype.prod_bool]
    exact Finset.prod_le_prod₀ (fun t _ => (hslot Z (f t)).1) (fun t _ => (hslot Z (f t)).2)
  have hupper (f : Fin 32 → (Fin N × ι × ι)) (Z : Config N) :
      (∏ t : Fin 32 × Bool, cut_tree_block_impulse D n N s
        (A (if t.2 then (f t.1).2.1 else (f t.1).2.2)) Z) ≤
      ∏ t : Fin 32 × Bool, cut_triple_abs_visit D n N s
        (A (if t.2 then (f t.1).2.1 else (f t.1).2.2)).i
        (A (if t.2 then (f t.1).2.1 else (f t.1).2.2)).j Z :=
    Finset.prod_le_prod₀ (fun t _ => (hterm _ _).1) (fun t _ => (hterm _ _).2)
  have hi (f : Fin 32 → (Fin N × ι × ι)) : Integrable (F f) μ := by
    have hm : Measurable (F f) := Finset.measurable_fun_prod _ fun t _ => by
      unfold cut_tree_incident_slot
      split <;> split <;> first | exact (hp _).abs.mul (hp _).abs | simp
    refine (haux f).1.mono' hm.aestronglyMeasurable (ae_of_all _ fun Z => ?_)
    rw [Real.norm_of_nonneg (hle f Z).1]
    exact (hle f Z).2.trans (hupper f Z)
  have hbudget (f : Fin 32 → (Fin N × ι × ι)) :
      (∫ Z, F f Z ∂μ) ≤ (C+K)*(N:ℝ)^((η-192/100)-((Finset.univ.image (code f)).card:ℝ)) := by
    by_cases hvalid : ∀ t, (f t).1 ∈ mark (f t).2.1 ∧ (f t).1 ∈ mark (f t).2.2
    · have H' := H s hs ι A hA f hvalid
      have hJ : IntegrableOn (fun Z => ∏ t : Fin 32 × Bool, cut_tree_block_impulse D n N s
           (A (if t.2 then (f t.1).2.1 else (f t.1).2.2)) Z) G μ := by
        refine (haux f).1.integrableOn.mono' (Finset.measurable_fun_prod _
          (fun t _ => cut_tree_block_impulse_meas D n N s hN _)).aestronglyMeasurable (ae_of_all _ fun Z => ?_)
        rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => (hterm _ _).1)]
        exact hupper f Z
      have hgood : (∫ Z in G, F f Z ∂μ) ≤ C*(N:ℝ)^((η-192/100)-((Finset.univ.image (code f)).card:ℝ)) :=
        (integral_mono_of_nonneg (ae_of_all _ fun Z => (hle f Z).1) hJ
          (ae_of_all _ fun Z => (hle f Z).2)).trans H'
      have htail := (integral_mono_of_nonneg (ae_of_all _ fun Z => (hle f Z).1) (haux f).1.integrableOn
        (ae_of_all _ fun Z => (hle f Z).2.trans (hupper f Z))).trans (haux f).2
      have hcard : (Finset.univ.image (code f)).card ≤ 224 := by
        exact (Finset.card_image_le).trans (by simp [slots])
      have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
      have hkaart : ((Finset.univ.image (code f)).card:ℝ) ≤ 224 := by exact_mod_cast hcard
      have hle' : K*(N:ℝ)^(-226:ℝ) ≤ K*(N:ℝ)^(η-192/100-((Finset.univ.image (code f)).card:ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
          (by dsimp [K]; positivity)
      rw [← integral_add_compl hg (hi f)]
      exact (add_le_add hgood (htail.trans hle')).trans_eq (by ring)
    · push_neg at hvalid
      obtain ⟨t,ht⟩ := hvalid
      have he : F f = 0 := by
        funext Z
        apply Finset.prod_eq_zero (Finset.mem_univ t)
        unfold cut_tree_incident_slot
        by_cases h₁ : (f t).1 ∈ mark (f t).2.1
        · have h₂ := ht h₁
          simp [h₂]
        · simp [h₁]
      rw [he]
      change (∫ _Z : Config N, (0:ℝ) ∂μ) ≤ _
      rw [integral_zero]
      dsimp [K]
      positivity
  refine ⟨?_,?_⟩
  · simp_rw [J,cut_tree_incident_expansion]
    exact integrable_finsetSum _ fun f _ => hi f
  · refine (cut_tree_incident_count (by omega : 0 < N) μ p mark code
      (show 0 ≤ C+K by dsimp [K]; positivity) hi hbudget).trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add hN', ← neg_div]
    exact (mul_assoc _ _ _).symm

end RieszChaos.ProofsB

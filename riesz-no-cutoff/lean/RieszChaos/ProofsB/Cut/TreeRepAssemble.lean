module

public import RieszChaos.ProofsB.Cut.TreeRepMarked
public import RieszChaos.ProofsB.Cut.TrpVisitProduct
public import RieszChaos.ProofsB.Cut.TrpForestInputs
public import RieszChaos.ProofsB.Cut.TriTailSplit

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

def cut_tree_repeat_tail_at (D : CutTrial) : Prop :=
  ∀ {δ : ℝ}, 0 < δ → ∀ P : ℝ,
    ∃ K ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin N, i ≠ j →
    (∫⁻ Z in (cut_tri_good_marks D s N δ)ᶜ,
      ENNReal.ofReal ((∫ u in (0:ℝ)..signH D.row N, |cut_raw D n N s i j u Z|)^2)
        ∂productLaw (D.F N) s N) ≤ ENNReal.ofReal (K * (N:ℝ)^(-P))

/-- The two-label repeated impulse with its retained visit multipliers,
including the complement of the marked law. -/
theorem cut_tree_rep_complete (D : CutTrial) (hD : cut_forest_ordinary D) (κ : Type) [Fintype κ]
    (HTail : cut_tree_repeat_tail_at D) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin N, ∀ V : CutVisitLabels κ i j,
    ∀ W : Config N → ℝ, (∀ Z, 0 ≤ W Z ∧ W Z ≤ 1) →
    (∀ Z, ENNReal.ofReal (W Z) ≤ cut_tree_rep_switches D V Z) →
    (∫ Z, (cut_triple_abs_visit D n N s i j Z)^2 * W Z ∂productLaw (D.F N) s N) ≤
      C*(N:ℝ)^η * signH D.row N * signRstar D.row N^(2*(D.row.d:ℝ)) *
        signM D.row N^Fintype.card κ := by
  obtain ⟨δ,hδ,C,hC,H⟩ := cut_tree_rep_marked D hD κ hη
  let p := (D.row.h:ℝ) + (D.row.Rstar:ℝ)*(2*(D.row.d:ℝ)) +
    ((D.row.m:ℝ)+2*(D.row.b:ℝ))*(Fintype.card κ:ℝ)
  obtain ⟨K,hK,HT⟩ := HTail hδ p
  refine ⟨C+K,by positivity,?_⟩
  filter_upwards [H,HT,eventually_ge_atTop (1:ℕ)] with N H HT hN
  intro s hs n hn i j V W hW hWV
  let μ := productLaw (D.F N) s N
  let G := cut_tri_good_marks D s N δ
  let R := signH D.row N * signRstar D.row N^(2*(D.row.d:ℝ)) *
    signM D.row N^Fintype.card κ
  let F := fun Z => (cut_triple_abs_visit D n N s i j Z)^2 * W Z
  have hg : MeasurableSet G := cut_tri_good_marks_measurable D (cut_forest_base hD).1 s hs N δ
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hNp : 0 < (N:ℝ) := zero_lt_one.trans_le hN'
  have hR : (N:ℝ)^(-p) = R := by
    dsimp [R,p,signH,signRstar,signM,signm,signB,lengthScale]
    rw [← Real.rpow_mul hNp.le,← Real.rpow_mul_natCast hNp.le,← Real.rpow_add hNp, ← Real.rpow_add hNp,
      ← Real.rpow_mul_natCast hNp.le,← Real.rpow_add hNp]
    congr 1
    push_cast
    ring
  have hR0 : 0 ≤ R := hR ▸ Real.rpow_nonneg hNp.le _
  have hgood : (∫⁻ Z in G, ENNReal.ofReal (F Z) ∂μ) ≤ ENNReal.ofReal (C*(N:ℝ)^η*R) := by
    refine (lintegral_mono fun Z => ?_).trans ((H s hs n hn i j V).trans_eq ?_)
    · dsimp only [F]
      rw [ENNReal.ofReal_mul (sq_nonneg _)]
      exact mul_le_mul' le_rfl (hWV Z)
    · congr 1
      dsimp [R]
      ring
  have hbad : (∫⁻ Z in Gᶜ, ENNReal.ofReal (F Z) ∂μ) ≤ ENNReal.ofReal (K*R) := by
    rw [← hR]
    refine (lintegral_mono fun Z => ENNReal.ofReal_le_ofReal ?_).trans (HT s hs n hn i j V.seed)
    exact mul_le_of_le_one_right (sq_nonneg _) (hW Z).2
  refine (cut_tri_tail_split μ G hg F (fun Z => mul_nonneg (sq_nonneg _) (hW Z).1)
    (by positivity) (mul_nonneg hK hR0) hgood hbad).trans ?_
  have h : K*R ≤ K*(N:ℝ)^η*R := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hK (Real.one_le_rpow hN' hη.le)) hR0
  refine (add_le_add le_rfl h).trans_eq ?_
  dsimp [R]
  ring

/-- E5 repeated prediction at a fixed trial. -/
def cut_tree_repeated_at (D : CutTrial) : Prop :=
  cut_uniform D (fun _ => 1) fun n N s K =>
    ∀ a b : CutTripleIndex N, cut_triple_same_prediction a b →
    let j := cut_six_count (a,b)
    (j = 3 ∨ j = 4) →
    let μ := productLaw (D.F N) s N
    let S := fun (c : CutTripleIndex N) (Z : Config N) => switchS D.row N (Z c.i) (Z c.k)
    (∫ Z, (cut_triple_abs_visit D n N s a.i a.j Z)^2 * S a Z * S b Z ∂μ) ≤
      K * signH D.row N * signRstar D.row N ^ (2 * (D.row.d : ℝ)) *
        signM D.row N ^ (j-2)

theorem cut_tree_repeated_of_tail (D : CutTrial) (hD : cut_forest_ordinary D)
    (HTail : cut_tree_repeat_tail_at D) :
    cut_tree_repeated_at D := by
  unfold cut_tree_repeated_at cut_uniform
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  intro η hη
  obtain ⟨C,hC,H₃⟩ := cut_tree_rep_complete D hD (Fin 1) HTail hη
  obtain ⟨K,hK,H₄⟩ := cut_tree_rep_complete D hD (Fin 2) HTail hη
  refine ⟨C+K,by positivity,?_⟩
  filter_upwards [H₃,H₄,eventually_ge_atTop (1:ℕ)] with N H₃ H₄ hN
  intro s hs a b hab j hc μ S
  let W := fun Z => S a Z * S b Z
  have hW (Z) : 0 ≤ W Z ∧ W Z ≤ 1 := by
    have ha := cut_triple_switch_le_one D.row N (Z a.i) (Z a.k)
    have hb := cut_triple_switch_le_one D.row N (Z b.i) (Z b.k)
    exact ⟨mul_nonneg ha.1 hb.1,mul_le_one₀ ha.2 hb.1 hb.2⟩
  have hM : 0 ≤ signM D.row N := by unfold signM signm signB lengthScale; positivity
  have hh := (signH_pos D.row hN).le
  have hR := (signRstar_pos D.row hN).le
  have hNη : 0 ≤ (N:ℝ)^η := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hW' (Z) : ENNReal.ofReal (W Z) = ENNReal.ofReal (S a Z) * ENNReal.ofReal (S b Z) :=
    ENNReal.ofReal_mul (cut_triple_switch_le_one D.row N _ _).1
  simp only [mul_one]
  rw [show (fun Z => (cut_triple_abs_visit D n N s a.i a.j Z)^2 * S a Z * S b Z) =
      (fun Z => (cut_triple_abs_visit D n N s a.i a.j Z)^2 * W Z) from
      funext (fun Z => mul_assoc _ _ _)]
  rcases hc with hc | hc
  · obtain ⟨V,HV⟩ := cut_triple_three_visit_product D.row a b
    have h := H₃ s hs n hn a.i a.j V W hW (fun Z => (hW' Z).trans_le (HV Z))
    refine h.trans ?_
    simp only [Fintype.card_fin, hc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hK) hNη) hh) (Real.rpow_nonneg hR _)) (pow_nonneg hM _)
  · obtain ⟨V,HV⟩ := cut_triple_four_visit_product D.row a b hc hab
    have h := H₄ s hs n hn a.i a.j V W hW (fun Z => ((hW' Z).trans (HV Z)).le)
    refine h.trans ?_
    simp only [Fintype.card_fin, hc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC) hNη) hh) (Real.rpow_nonneg hR _)) (pow_nonneg hM _)

end RieszChaos.ProofsB

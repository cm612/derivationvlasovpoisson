module
public import RieszChaos.ProofsB.Cut.PathRepMarked
public import RieszChaos.ProofsB.Cut.TreeRepAssemble

public import RieszChaos.ProofsB.Cut.TreeRepMarked
public import RieszChaos.ProofsB.Cut.TrpVisitProduct
public import RieszChaos.ProofsB.Cut.TrpForestInputs
public import RieszChaos.ProofsB.Cut.TriTailSplit

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set Function
open scoped ENNReal InnerProductSpace

theorem cut_path_rep_complete (D : CutTrial) (henv : cut_path_envelope_at D) (hloc : cut_path_local_at D)
    (hlip : cut_path_lip_at D) (κ : Type) [Fintype κ]
    (HTail : cut_tree_repeat_tail_at D) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin N, ∀ V : CutVisitLabels κ i j,
    ∀ W : Config N → ℝ, (∀ Z, 0 ≤ W Z ∧ W Z ≤ 1) →
    (∀ Z, ENNReal.ofReal (W Z) ≤ cut_tree_rep_switches D V Z) →
    (∫ Z, (cut_triple_abs_visit D n N s i j Z)^2 * W Z ∂productLaw (D.F N) s N) ≤
      C*(N:ℝ)^η * signH D.row N * signRstar D.row N^(2*(D.row.d:ℝ)) *
        signM D.row N^Fintype.card κ := by
  obtain ⟨δ,hδ,C,hC,H⟩ := cut_path_rep_marked D henv hloc hlip κ hη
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
  have hg : MeasurableSet G := cut_path_marks_measurable D (cut_path_trial D) s hs N δ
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


end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.Cut.PathTreeShellIntegrated
public import RieszChaos.ProofsB.Cut.TrpRepeated

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal

def cut_path_pair_star {N : ℕ} (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : CutForest (N := N) Bool 1 where
  child b := if b then j else k
  parent _ := i
  depth t := if t = j ∨ t = k then 1 else 0
  bound t := by split <;> decide
  lower t ht := by
    simp only [or_false,hij,hik,ite_false]
    exact ht
  active b := by cases b <;> simp
  cover t ht := by
    by_cases h : t = j ∨ t = k
    · rcases h with rfl|rfl
      · exact ⟨true,rfl⟩
      · exact ⟨false,rfl⟩
    · simp [h] at ht
  injective := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact False.elim (hjk h.symm)
    · exact False.elim (hjk h)
    · rfl

set_option maxHeartbeats 500000 in
theorem cut_path_pair_good (D : CutTrial) (henv : cut_path_envelope_at D)
    (hloc : cut_path_local_at D) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ (i j k : Fin N), i ≠ j → i ≠ k → j ≠ k →
    (∫⁻ Z in cut_tri_good_marks D s N δ,
        ENNReal.ofReal (cut_triple_abs_visit D n N s i j Z * cut_triple_abs_visit D n N s i k Z)
        ∂productLaw (D.F N) s N) ≤
      ENNReal.ofReal (C * (N:ℝ)^η * (signH D.row N * signRstar D.row N^(1+(D.row.d:ℝ)))^2) := by
  have hη' : 0 < η/2 := by positivity
  obtain ⟨δ,hδ,K,hK,H⟩ := cut_path_tree_shell_integrated D henv hloc 1 hη'
  let J : ℝ≥0∞ := (2*4^1)^Module.finrank ℝ (Bool → Pos)
  have hJ : J ≠ ⊤ := by unfold J; finiteness
  refine ⟨δ,hδ,J.toReal*K.toReal^2,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N H hN
  intro s hs n hn i j k hij hik hjk
  let T := cut_path_pair_star i j k hij hik hjk
  let G := cut_tri_good_marks D s N δ
  have hG : MeasurableSet G := cut_path_marks_measurable D (cut_path_trial D) s hs N δ
  have HM := H s hs n hn Bool T (fun _ => true) (fun _ => none)
    (fun _ _ h => by cases h) G Subset.rfl hG
  have hc : Fintype.card {a : Bool // (fun _ : Bool => true) a = true} = 2 := by
    exact (Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => rfl))).trans Fintype.card_bool
  have hn0 : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let h := signH D.row N
  let R := signRstar D.row N^(1+(D.row.d:ℝ))
  let X := (N:ℝ)^(η/2)
  have hh : 0 ≤ h := (signH_pos D.row hN).le
  have hR : 0 ≤ R := Real.rpow_nonneg (signRstar_pos D.row hN).le _
  have hX : 0 ≤ X := by positivity
  have hF (Z : Config N) :
      (∏ a, cut_tree_integrated_factor D n N s (T.child a) (T.parent (T.child a)) true none Z) =
      ENNReal.ofReal (cut_triple_abs_visit D n N s i j Z * cut_triple_abs_visit D n N s i k Z) := by
    have hP : 0 ≤ cut_triple_abs_visit D n N s i j Z :=
      intervalIntegral.integral_nonneg hh (fun _ _ => abs_nonneg _)
    rw [ENNReal.ofReal_mul hP,Fintype.prod_bool]
    simp only [T,cut_path_pair_star,cut_tree_integrated_factor,ite_true,ite_false,Bool.false_eq_true,
      Option.elim,cut_triple_abs_visit,cut_triple_raw_symm D n N s j i,
      cut_triple_raw_symm D n N s k i]
  simp_rw [hF] at HM
  refine HM.trans_eq ?_
  simp only [hc,Fintype.prod_bool,ite_true,Option.elim]
  change J * ((K * ENNReal.ofReal X * ENNReal.ofReal R) *
    (K * ENNReal.ofReal X * ENNReal.ofReal R)) * ENNReal.ofReal h^2 = _
  have hx : X^2 = (N:ℝ)^η := by
    dsimp [X]
    rw [← Real.rpow_mul_natCast hn0.le]
    congr 1
    push_cast
    ring
  rw [← hx]
  simp (disch := positivity) only [ENNReal.ofReal_mul,ENNReal.ofReal_pow,
    ENNReal.ofReal_toReal hJ,ENNReal.ofReal_toReal hK]
  simp only [pow_two,h,R]
  ac_rfl

end RieszChaos.ProofsB

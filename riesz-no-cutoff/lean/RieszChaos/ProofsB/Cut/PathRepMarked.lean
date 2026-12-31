module
public import RieszChaos.ProofsB.Cut.PathRepGood

public import RieszChaos.ProofsB.Cut.TreeRepGood

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- The repeated seed pays (h R_*^{2d}) and each attached switch pays
(M), with an arbitrary positive power loss. -/
theorem cut_path_rep_marked (D : CutTrial) (henv : cut_path_envelope_at D) (hloc : cut_path_local_at D)
    (hlip : cut_path_lip_at D) (κ : Type) [Fintype κ]
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ i j : Fin N, ∀ V : CutVisitLabels κ i j,
    (∫⁻ Z in cut_tri_good_marks D s N δ,
      ENNReal.ofReal ((∫ u in (0:ℝ)..signH D.row N, |cut_raw D n N s i j u Z|)^2) *
      cut_tree_rep_switches D V Z ∂productLaw (D.F N) s N) ≤
      ENNReal.ofReal (C*(N:ℝ)^η * signH D.row N * signRstar D.row N^(2*(D.row.d:ℝ)) *
        signM D.row N^Fintype.card κ) := by
  let k := Fintype.card κ
  let e := η/(2*((k:ℝ)+2))
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨δ,hδ,B,hB,H⟩ := cut_path_rep_good D henv hloc hlip κ he
  obtain ⟨L,hL,Hlog⟩ := cut_repeat_dyadic_count (η/4) (by positivity)
  refine ⟨δ,hδ,B.toReal*L^2,by positivity,?_⟩
  filter_upwards [H,Hlog,eventually_ge_atTop (1:ℕ)] with N H Hlog hN
  intro s hs n hn i j V
  refine (H s hs n hn i j V).trans ?_
  have hNp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hH := signH_pos D.row hN
  have hR := signRstar_pos D.row hN
  have hM : 0 ≤ signM D.row N := by unfold signM signm signB lengthScale; positivity
  let I := Finset.range (Nat.log 2 N+2)
  let m := (I.card:ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hlog : m ≤ L*(N:ℝ)^(η/4) := by
    change ‖m‖ ≤ L*(N:ℝ)^(η/4)*‖(1:ℝ)‖ at Hlog
    simpa only [Real.norm_of_nonneg hm,norm_one,mul_one] using Hlog
  have hp : ((N:ℝ)^e)^k.succ.succ = (N:ℝ)^(η/2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNp.le]
    congr 1
    push_cast
    dsimp [e]
    field_simp
    <;> ring
  have hpow : ((N:ℝ)^(η/4))^2 * (N:ℝ)^(η/2) = (N:ℝ)^η := by
    rw [← Real.rpow_mul_natCast hNp.le,← Real.rpow_add hNp]
    congr 1
    ring
  rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_pow (Real.rpow_nonneg hNp.le e), ← ENNReal.ofReal_pow hM,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change _ * ((N:ℝ)^e)^(k+2) * _ ≤ _
  rw [show k+2 = k.succ.succ by rfl,hp]
  calc
    _ ≤ B.toReal*((L*(N:ℝ)^(η/4))^2 * signH D.row N * signRstar D.row N^(2*(D.row.d:ℝ))) *
        (N:ℝ)^(η/2) * signM D.row N^k := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hm hlog 2) hH.le) (Real.rpow_nonneg hR.le _))
          ENNReal.toReal_nonneg) (by positivity)) (pow_nonneg hM _)
    _ = _ := by
      rw [mul_pow, ← hpow, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      dsimp only [k]
      ring

end RieszChaos.ProofsB

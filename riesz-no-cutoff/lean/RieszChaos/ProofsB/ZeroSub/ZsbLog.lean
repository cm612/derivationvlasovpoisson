module

public import RieszChaos.ProofsB.ZeroSub.ZsbDefs
public import RieszChaos.ProofsB.VarSup.PicardAffine

/-! # Uniform polynomial bounds for logarithmic jets of the rows -/
@[expose] public section

open Set
open scoped ContDiff

namespace RieszChaos.ProofsB

open VarSupPicard

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {E : ℝ → Pos → Pos}

theorem zsb_eta_cost {N : ℕ} (hN : 1 ≤ N) {l : ℝ} (hl : 0 < l) :
    zovEta N ^ (-(2*l)) ≤ (1/2 : ℝ)^(-(2*l)) * (N : ℝ)^(4*l) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) := by linarith
  have h : (1/2 : ℝ) * (N : ℝ)^(-2 : ℝ) ≤ zovEta N := by
    refine le_min (mul_le_of_le_one_right (by norm_num) ?_)
      (mul_le_of_le_one_left (by positivity) (by norm_num))
    exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h (by linarith : -(2*l) ≤ 0)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hp.le,
    show (-2 : ℝ) * -(2*l) = 4*l by ring]

theorem zsb_relative_jets (H : ZsbFamily α T f F E) (n : ℕ) {l : ℝ}
    (hl : 0 < l) (hu : l < 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ N : ℕ, 1 ≤ N →
      ∀ t ∈ profileTimeInterval T, ∀ z,
      ‖iteratedFDeriv ℝ i (F N t) z‖ ≤ C * (N : ℝ)^(4*l) * F N t z := by
  induction n with
  | zero => exact ⟨1, le_rfl, fun _ h h' => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨C,hC,hi⟩ := ih
    obtain ⟨B,hB,hb⟩ := H.deriv (n+1) (by omega) l hl hu
    let D := B * (1/2 : ℝ)^(-(2*l))
    refine ⟨max C D, hC.trans (le_max_left _ _), fun i hi1 hin N hN t ht z => ?_⟩
    have hz := (H.prob N t ht).1 z
    by_cases h : i ≤ n
    · exact (hi i hi1 h N hN t ht z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hz)
    obtain rfl : i = n + 1 := by omega
    refine (hb N hN t ht z).2.trans (mul_le_mul_of_nonneg_right ?_ hz)
    refine (mul_le_mul_of_nonneg_left (zsb_eta_cost hN hl) hB).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem zsb_log_jets (H : ZsbFamily α T f F E) (n : ℕ) {l : ℝ}
    (hl : 0 < l) (hu : l < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T, ∀ z,
      ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (fun x => Real.log (F N t x)) z‖ ≤ C * (N : ℝ)^(4*l) := by
  let a := l / ((n : ℝ) + 1)
  have ha : 0 < a := by unfold a; positivity
  have hau : a < 1/2 := (div_le_self hl.le (by simp : 1 ≤ (n : ℝ) + 1)).trans_lt hu
  obtain ⟨B,hB,hb⟩ := zsb_relative_jets H n ha hau
  have hp := RelativeLogConstantN_pos n
  have hB' : 0 < B := by linarith
  refine ⟨RelativeLogConstantN n * B^n, by positivity, fun N hN t ht z i hi hin => ?_⟩
  let R := B * (N : ℝ)^(4*a)
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow hn (by positivity))
  have hc : ContDiff ℝ n (F N t) := (H.smooth N t ht).of_le (by simp)
  have hz := (H.trans N hN).positive t ht
  have hj : ∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ x ∈ (univ : Set Phase),
      ‖iteratedFDerivWithin ℝ j (F N t) univ x‖ ≤ R^j * F N t x := by
    intro j hj hjn x _
    rw [iteratedFDerivWithin_univ]
    exact (hb j hj hjn N hN t ht x).trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hr (by omega)) (hz x).le)
  have h := (relative_partition_log_N n univ _ R uniqueDiffOn_univ hc.contDiffOn
    (fun x _ => hz x) (zero_le_one.trans hr) hj).2 i hi hin z (mem_univ z)
  rw [iteratedFDerivWithin_univ] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hin) hp.le).trans ?_)
  unfold R
  rw [mul_pow, ← mul_assoc, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hn
  unfold a
  field_simp
  nlinarith

#print axioms zsb_eta_cost
#print axioms zsb_relative_jets
#print axioms zsb_log_jets

end RieszChaos.ProofsB

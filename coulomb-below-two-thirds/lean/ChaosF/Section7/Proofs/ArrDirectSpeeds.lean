module

public import ChaosF.Section7.Proofs.StgPairs
public import ChaosF.Section7.Proofs.ArrRepeatShift

/-! # Speed and step scales for the direct pair tests -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7

theorem arr_direct_speeds (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) :
    ∃ n : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      n ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) →
      dPlus L.I.h N ≤ (N:ℝ)^6 ∧
        ∀ (Z : Config N) (i j : Fin N), ‖(Z i).2‖ ≤ logScale N^2 →
          ‖(Z j).2‖ ≤ logScale N^2 → ∀ z,
            Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j →
              spd F L b Z i j ∈ Icc (scBf N/2) (4*logScale N^2) ∧
              spd F L b Z i j ≤ 2*L.I.pu F.E b (Z i) (Z j) := by
  obtain ⟨N₀,hscale⟩ := stg_pair_scales P Bs T pad Cf cf κ
  refine ⟨N₀+3,?_⟩
  intro F N L b hN h hL
  obtain ⟨A,hL⟩ := hL
  have hn : 3 ≤ N := by omega
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hh : 0 < L.I.h := by
    rcases hL.level with he|he <;> rw [he.1] <;> exact Real.rpow_pos_of_pos hn₀ _
  have hlow : ((N:ℝ)^10)⁻¹ ≤ L.I.h := by
    rw [← Real.rpow_natCast,← Real.rpow_neg hn₀.le]
    rcases hL.level with he|he <;> rw [he.1] <;>
      exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  refine ⟨arr_rep_dPlus_le h.two hh hlow,?_⟩
  obtain ⟨hτpad,hsm,hlog,_⟩ := hscale F N (L.I.from' b) (by omega) h
  intro Z i j hi hj z hf
  obtain ⟨hlo,hhi,hvel⟩ := stg_pair_speed F L b Z P Bs T pad Cf cf κ z h hτpad hsm hlog
    (ypos F L b Z) (Icc L.I.b L.T') i j hi hj hf hn
  have hB : 0 ≤ scBf N := Real.rpow_nonneg hn₀.le _
  have hu₀ : 0 ≤ spd F L b Z i j := (div_nonneg hB (by norm_num)).trans hlo
  have hu : scBf N/4 ≤ spd F L b Z i j := by linarith
  have hvel' := (hvel _ hu le_rfl (by linarith)).1
  have hlog' := (tasm_logScale N hn).2.1
  refine ⟨⟨hlo,hhi.trans ?_⟩,?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlog' 2) (by norm_num)
  · have hv : ‖(Z i).2-(Z j).2‖ ≤ L.I.pu F.E b (Z i) (Z j) := le_max_left _ _
    linarith only [hv,hvel']

end ChaosF.Proofs

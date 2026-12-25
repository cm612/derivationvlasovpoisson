module

public import ChaosF.Section9.Proofs.LngBBarrier
public import ChaosF.Section9.Proofs.LngBGuardScale

/-! # Ordinary and mild secondary groups (L10032–10082) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set

theorem lngB_ordinary (P : Pm) (hPC : 0 < P.C) (Cf : ℝ) (hCf : 0 < Cf) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ {T pad cf : ℝ} {f : ℝ → Phase → ℝ}
      (D : Block N), Ready P D T pad Cf cf f → D.tf < pad → ∀ H, IsHistory D H →
      ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ entry D H j →
        (¬ Sec D j → ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ 2 * sc xD N) ∧
        (Sec D j → ¬ Strong D j → ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ sc xDm N) := by
  obtain ⟨Na, h₁⟩ := lngB_guard_scale Cf hCf P.m₀
  obtain ⟨Nb, h₂⟩ := lngB_force_scale P hPC Cf hCf
  refine ⟨max Na Nb, ?_⟩
  intro N hlarge hN T pad cf f D hready hpad H hh u hu j he
  have hD := hready.physical
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < D.ε := Real.rpow_pos_of_pos hn _
  have hnum (v : ℝ) (hv : v ∈ Icc 0 D.tf) :=
    h₂ N (by omega) hN v ⟨hv.1, hv.2.trans hD.range.2⟩
  have hbase (d a U : ℝ)
      (hc : (d = sc xD N ∧ a = 2 * d ∧ U = sc xs N) ∨
        (d = sc xDm N ∧ a = d ∧ U = sc xUm N))
      (hsep : ∀ i ∈ grp D j, ∀ k ∈ grp D j, i ≠ k →
        ¬ Meets D (100 * sc xT N * d) (10 * U) i k) :
      ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ a := by
    obtain ⟨_, ha, hU, hspeed, hr, hae, hm⟩ := h₁ N (by omega) hN D.β hD.beta d a U hc
    by_cases hj : j ∈ D.O
    · have h0 : u = 0 := le_antisymm (by simpa [entry, hj] using he) hu.1
      rw [h0, lngB_bar_zero D hD hpad j, sub_self, norm_zero]
      exact ha.le
    have hcard : ((grp D j).card : ℝ) ≤ P.m₀ := by exact_mod_cast hready.launch.size j hj
    have hpos : 0 ≤ 16 * Real.pi * (charge N / D.ε) / U := by unfold charge; positivity
    have hspeed' := (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD.range.2 hCf.le)).trans hspeed
    refine lngB_fast_group hN hready.data D hD hpad P hready.force H hh ha hU hspeed' hae j
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard hpos)).trans hm) ?_ hnum hu he
    intro i hi k hk hne hit
    obtain ⟨v, hv, hx, hw⟩ := hit
    refine hsep i hi k hk hne ⟨v, hv, hx.trans (le_trans ?_ hr), hw⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hD.range.2 (by norm_num)) ha.le)
  have hrad (x : ℝ) : 100 * sc xT N * sc x N = 100 * sc (xT + x) N := by
    unfold sc
    rw [mul_assoc, Real.rpow_add hn]
  constructor
  · intro hsec
    refine hbase (sc xD N) _ (sc xs N) (.inl ⟨rfl, rfl, rfl⟩) ?_
    intro i hi k hk hne hit
    rw [hrad] at hit
    exact hsec ⟨i, hi, k, hk, hne, hit⟩
  · intro hsec hnstr
    refine hbase (sc xDm N) _ (sc xUm N) (.inr ⟨rfl, rfl, rfl⟩) ?_
    intro i hi k hk hne hit
    rw [hrad] at hit
    exact hnstr ⟨hsec, i, hi, k, hk, hne, hit⟩

end ChaosF.Proofs

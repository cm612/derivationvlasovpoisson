module

public import RieszChaos.ProofsB.Cut.AsmVisitGate
public import RieszChaos.ProofsB.Cut.AsmMovingSplit

@[expose] public section
namespace RieszChaos.ProofsB

open Set

/-- At early offsets the gate and its first derivative both vanish. -/
theorem cut_asm_early_gate (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) {u : ℝ}
    (hu : u ∈ Icc 0 (20*signm D.row N)) :
    cutEta D.χ D.row N u = 0 ∧ deriv (cut_asm_eta_smooth D N) u = 0 := by
  have hm := swi_m_pos D.row hN
  constructor
  · rw [cutEta,D.hχ.eq_one (u/(20*signm D.row N)) (div_nonneg hu.1 (by positivity))
      ((div_le_one (by positivity)).2 hu.2),sub_self]
  · obtain ⟨C,_,H⟩ := cut_asm_gate_deriv_support D
    have h := H N hN u
    rw [ite_eq_right (fun h' => (not_lt_of_ge hu.2) h'.1),mul_zero] at h
    exact (mul_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))).resolve_left hm.ne'

/-- The reference visits occur only in the late offsets used by E4 and E5. -/
theorem cut_asm_early_visit (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (i j : Fin N) (Z : Config N) {u : ℝ}
    (hu : u ∈ Icc 0 (20*signm D.row N)) :
    cut_asm_visit_jet D n s i j u Z = 0 := by
  obtain ⟨hη,hη'⟩ := cut_asm_early_gate D hN hu
  simp [cut_asm_visit_jet,hη,hη']

end RieszChaos.ProofsB

module
public import RepulsiveChaos.Restart.Shell.Upper
public import RepulsiveChaos.Restart.Shell.Residual
public import RepulsiveChaos.Restart.Shell.Pure

@[expose] public section
namespace RepulsiveChaos
open Set Filter Topology MeasureTheory

/-- `Valid` is monotone in the constant. -/
theorem restart_valid_mono {δ σ : ℝ} {N : ℕ} {C C' : ℝ} {sh : RestartShell} (hC : C ≤ C')
    (h : sh.Valid δ σ N C) : sh.Valid δ σ N C' := by
  unfold RestartShell.Valid at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8, h9, h10, h11, ?_, ?_⟩
  · intro x
    exact le_trans (h7 x) (div_le_div_of_nonneg_right hC (sq_nonneg _))
  · intro x hx hxc n hn
    exact le_trans (h12 x hx hxc n hn)
      (div_le_div_of_nonneg_right hC (mul_nonneg (pow_nonneg h1.le n) (sq_nonneg _)))
  · intro x y
    exact le_trans (h13 x y)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
        (mul_nonneg h1.le (sq_nonneg _)))

/-- Splitting of the dyadic piece sum: the merged interface `m, m+1` and the residual `0`. -/
theorem sum_split_pieces {m M : ℕ} (hm : 1 ≤ m) (hM : m+2 ≤ M) (P G : ℕ → Pos → Pos)
    (hG : ∀ k y, G k y = if k+1 < m then P (k+1) y else if k+1 = m then P m y + P (m+1) y
      else P (k+2) y) (x : Pos) :
    ∑ j ∈ Finset.range (M+1), P j x = P 0 x + ∑ k ∈ Finset.range (M-1), G k x := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a+1 := ⟨m-1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, M = a+1+2+b := ⟨M-(a+1+2), by omega⟩
  have hLow : ∑ j ∈ Finset.range (a+1+2), P j x =
      ∑ j ∈ Finset.range a, P (j+1) x + P 0 x + P (a+1) x + P (a+1+1) x := by
    rw [show a+1+2 = (a+1+1)+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ']
  have hLHS : ∑ j ∈ Finset.range (a+1+2+b+1), P j x =
      ∑ j ∈ Finset.range (a+1+2), P j x + ∑ j ∈ Finset.range (b+1), P (a+1+2+j) x := by
    rw [show a+1+2+b+1 = (a+1+2)+(b+1) by ring]
    exact Finset.sum_range_add (fun j => P j x) _ _
  have h1 : ∑ k ∈ Finset.range a, G k x = ∑ k ∈ Finset.range a, P (k+1) x :=
    Finset.sum_congr rfl (fun k hk => by
      have hk' := Finset.mem_range.mp hk
      rw [hG k x, if_pos (show k+1 < a+1 by omega)])
  have h2 : G a x = P (a+1) x + P (a+1+1) x := by
    rw [hG a x, if_neg (show ¬ (a+1 < a+1) by omega), if_pos rfl]
  have h3 : ∑ j ∈ Finset.range (b+1), G (a+1+j) x = ∑ j ∈ Finset.range (b+1), P (a+1+2+j) x :=
    Finset.sum_congr rfl (fun j _ => by
      rw [hG (a+1+j) x, if_neg (show ¬ (a+1+j+1 < a+1) by omega),
        if_neg (show ¬ (a+1+j+1 = a+1) by omega), show a+1+j+2 = a+1+2+j by ring])
  have hR : ∑ k ∈ Finset.range (a+1+2+b-1), G k x =
      ∑ k ∈ Finset.range a, G k x + G a x + ∑ j ∈ Finset.range (b+1), G (a+1+j) x := by
    rw [show a+1+2+b-1 = (a+1)+(b+1) by omega, Finset.sum_range_add, Finset.sum_range_succ]
  rw [hLHS, hLow, hR, h1, h2, h3]
  abel

/-- The enumeration of the non-residual shells: lower pieces `j = k+1 < m`, the merged interface
at `k+1 = m` and upper pieces `j = k+2 > m`. -/
noncomputable def restartFamily (χ : ℝ → ℝ) (δ σ : ℝ) (N : ℕ) (ε : ℝ) (m k : ℕ) : RestartShell :=
  if k+1 < m then ⟨(2:ℝ)^(k+1-1)*ε, nearPiece χ δ σ N ε (k+1), false⟩
  else if k+1 = m then
    ⟨coreRadius δ N, fun x => nearPiece χ δ σ N ε m x + nearPiece χ δ σ N ε (m+1) x, true⟩
  else ⟨(2:ℝ)^(k+2-1)*ε, nearPiece χ δ σ N ε (k+2), false⟩

/-- (RD11) Assembly of `restart_shell_decompose`: `M-1` shells from the pieces `1..M` (the pieces
`m, m+1` merged), the residual `nearPiece 0`. -/
theorem restart_shell_decompose_assembly (δ σ : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∃ m : ℕ, (m:ℝ) ≤ C*logScale N ∧
      ∃ sh : Fin m → RestartShell, (∀ k, (sh k).Valid δ σ N C) ∧
        ∃ K₀ : Pos → Pos, Continuous K₀ ∧
          (∀ x, K₀ (-x) = -K₀ x) ∧
          (∀ x, 4*(N:ℝ)^(-5:ℝ) < ‖x‖ → K₀ x=0) ∧
          (∀ x, ‖K₀ x‖ ≤ C*(coreRadius δ N)^(-2:ℝ)) ∧
          (∀ x, nearForce χ δ σ N x = K₀ x+∑ k, (sh k).kernel x) := by
  obtain ⟨Cl, hCl, Nl, hl⟩ := lower_piece_valid hχ δ σ hδ hδ' hσ hσ'
  obtain ⟨Cu, hCu, Nu, hu⟩ := upper_piece_valid hχ δ σ hδ hδ' hσ hσ'
  obtain ⟨Ci, hCi, Ni, hi⟩ := interface_shell_valid hχ δ σ hδ hδ' hσ hσ'
  obtain ⟨Cr, hCr, Nr, hr⟩ := residual_piece_props hχ δ σ hδ hδ' hσ hσ'
  obtain ⟨N₁, hN₁, hdy⟩ := restart_dyadic_params δ hδ hδ'
  obtain ⟨Ctot, hCtot⟩ : ∃ Ctot : ℝ, Ctot = max (max Cl Cu) (max Ci Cr) + 9 := ⟨_, rfl⟩
  have hmax1 : Cl ≤ max (max Cl Cu) (max Ci Cr) := le_trans (le_max_left Cl Cu) (le_max_left _ _)
  have hmax2 : Cu ≤ max (max Cl Cu) (max Ci Cr) := le_trans (le_max_right Cl Cu) (le_max_left _ _)
  have hmax3 : Ci ≤ max (max Cl Cu) (max Ci Cr) := le_trans (le_max_left Ci Cr) (le_max_right _ _)
  have hmax4 : Cr ≤ max (max Cl Cu) (max Ci Cr) := le_trans (le_max_right Ci Cr) (le_max_right _ _)
  have hCl' : Cl ≤ Ctot := by linarith
  have hCu' : Cu ≤ Ctot := by linarith
  have hCi' : Ci ≤ Ctot := by linarith
  have hCr' : Cr ≤ Ctot := by linarith
  have hC9 : (9:ℝ) ≤ Ctot := by linarith
  refine ⟨Ctot, by linarith, max N₁ (max Nl (max Nu (max Ni Nr))), fun N hN h2 => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨hN1, hNl', hNu', hNi', hNr'⟩ := hN
  have hNpos : (0:ℝ) < N := by
    have : (2:ℝ) ≤ N := by exact_mod_cast h2
    linarith
  have hc : 0 < coreRadius δ N := Real.rpow_pos_of_pos hNpos _
  obtain ⟨M, m, ε, hd, hMle⟩ := hdy N hN1
  have hm1 : 1 ≤ m := hd.m_pos
  have hmM : m + 2 ≤ M := hd.gap
  have hfam : ∀ k, k < M-1 → (restartFamily χ δ σ N ε m k).Valid δ σ N Ctot := by
    intro k hk
    unfold restartFamily
    split_ifs with h1 h2
    · exact restart_valid_mono (by linarith) (hl N hNl' M m ε hd (k+1) (by omega) (by omega))
    · exact restart_valid_mono (by linarith) (hi N hNi' M m ε hd)
    · exact restart_valid_mono (by linarith) (hu N hNu' M m ε hd (k+2) (by omega) (by omega))
  obtain ⟨hcont0, hodd0, hsupp0, hbd0⟩ := hr N hNr' M m ε hd
  have hG : ∀ k y, (restartFamily χ δ σ N ε m k).kernel y =
      if k+1 < m then nearPiece χ δ σ N ε (k+1) y
      else if k+1 = m then nearPiece χ δ σ N ε m y + nearPiece χ δ σ N ε (m+1) y
      else nearPiece χ δ σ N ε (k+2) y := by
    intro k y
    unfold restartFamily
    split_ifs <;> rfl
  refine ⟨M-1, ?_, fun k => restartFamily χ δ σ N ε m k.val, fun k => hfam k.val k.isLt,
    nearPiece χ δ σ N ε 0, hcont0, hodd0, hsupp0, ?_, ?_⟩
  · have hlog := logScale_ge_one' h2
    have hMR : ((M-1 : ℕ) : ℝ) ≤ (M:ℝ) := by exact_mod_cast Nat.sub_le M 1
    nlinarith [mul_nonneg (sub_nonneg.2 hC9) (by linarith : (0:ℝ) ≤ logScale N)]
  · intro x
    exact le_trans (hbd0 x) (mul_le_mul_of_nonneg_right hCr' (Real.rpow_nonneg hc.le _))
  · intro x
    rw [nearForce_pieces hχ hd x]
    have key := sum_split_pieces hm1 hmM (fun j y => nearPiece χ δ σ N ε j y)
      (fun k y => (restartFamily χ δ σ N ε m k).kernel y) hG x
    beta_reduce at key
    have hfin : ∑ k : Fin (M-1), (restartFamily χ δ σ N ε m k.val).kernel x =
        ∑ k ∈ Finset.range (M-1), (restartFamily χ δ σ N ε m k).kernel x :=
      Fin.sum_univ_eq_sum_range (fun k => (restartFamily χ δ σ N ε m k).kernel x) (M-1)
    rw [key, hfin]

end RepulsiveChaos

module

public import RieszChaos.ProofsB.Cut.MovingPerm
public import RieszChaos.ProofsB.Cut.TrpSymm
public import RieszChaos.ProofsB.Cut.CutSymmetry

@[expose] public section
namespace RieszChaos.ProofsB

theorem cut_perm_predicted (D : CutTrial) (n N : ℕ) (s : ℝ) (σ : Equiv.Perm (Fin N))
    (i j k : Fin N) (u : ℝ) (Z : Config N) :
    predictedPath D.α D.χ D.row D.flow.Φ n s N i j k u (Z ∘ σ) =
    predictedPath D.α D.χ D.row D.flow.Φ n s N (σ i) (σ j) (σ k) u Z := by
  simp only [predictedPath,ne_eq,σ.apply_eq_iff_eq,cut_perm_tested D n N s σ,
    cut_perm_background D n N s σ,Function.comp_apply]

theorem cut_perm_switch (D : CutTrial) (N : ℕ) (σ : Equiv.Perm (Fin N))
    (i j : Fin N) (Z : Config N) :
    cutSwitch D.χ D.row i j (Z ∘ σ) = cutSwitch D.χ D.row (σ i) (σ j) Z := by
  unfold cutSwitch
  congr 1
  exact Finset.prod_equiv σ (fun a => by simp) (fun _ _ => rfl)

theorem cut_swap_switch (D : CutTrial) {N : ℕ} (i j : Fin N) (Z : Config N) :
    cutSwitch D.χ D.row i j Z = cutSwitch D.χ D.row j i Z := by
  unfold cutSwitch
  rw [cut_triple_index_symm i j]
  exact congrArg (fun x : ℝ => 1 - x) (Finset.prod_congr rfl fun _ _ => mul_comm _ _)

theorem cut_primitive_symmetric (D : CutTrial) (n N : ℕ) :
    ∀ s (σ : Equiv.Perm (Fin N)) Z, cut_primitive D n N s (Z ∘ σ) = cut_primitive D n N s Z := by
  apply cut_P_symmetric_conditional
  · intro s i j u Z
    unfold cutL
    rw [cut_triple_raw_symm D n N s i j,cut_swap_switch D i j]
  · intro s σ i j u Z
    simp only [cutL,cut_perm_switch D N σ,cut_raw,cutPredictedSymbol,cut_perm_predicted D n N s σ]

end RieszChaos.ProofsB

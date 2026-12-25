module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section6.Proofs.GuardIntegrals

/-! # Attainment of the impact radius for a directly compared pair -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_direct_impact {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (b : Bool)
    (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N) (hok : L.Ok F Λ) (i j : Fin N) :
    let r := L.I.pr F.E b (Z i) (Z j)
    F.E.ε N ≤ r ∧
      (∀ u ∈ Icc L.I.a L.I.b, r ≤ max (F.E.ε N) ‖(F.rel (L.I.from' b) Z i j u).1‖) ∧
      ∃ s ∈ Icc L.I.a L.I.b, ‖(F.rel (L.I.from' b) Z i j s).1‖ ≤ r := by
  intro r
  let J := Icc L.I.a L.I.b
  let f := fun u => max (F.E.ε N) ‖(F.rel (L.I.from' b) Z i j u).1‖
  have hsub : J ⊆ Icc F.α F.θ := Icc_subset_Icc hok.start (hok.suffix.trans hok.stop)
  have hcont : ContinuousOn f J :=
    continuousOn_const.sup' (((guard_rel_cont (L.I.from' b) Z P Bs T pad Cf cf h i j).fst.mono hsub).norm)
  have hcomp : IsCompact (f '' J) := isCompact_Icc.image_of_continuousOn hcont
  have hnon : (f '' J).Nonempty := (nonempty_Icc.mpr hok.order).image f
  have hmin : r ∈ f '' J := hcomp.sInf_mem hnon
  obtain ⟨s, hs, hsr⟩ := hmin
  refine ⟨(le_max_left _ _).trans_eq hsr, ?_, ⟨s, hs, (le_max_right _ _).trans_eq hsr⟩⟩
  intro u hu
  exact csInf_le hcomp.bddBelow ⟨u, hu, rfl⟩

end ChaosF.Proofs

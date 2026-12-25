module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.ArrProbeScales
public import ChaosF.Section6.Proofs.PairCapFast

/-! # Coarse degree bounds for fine visits -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 Classical

theorem arr_visit_coarse_degree {N : ℕ} {F : Pred} {s : ℝ} {Z : Config N}
    {S' S : Finset (Fin N)} {Λ : ℝ} (hsub : S ⊆ S') (hcoarse : F.Coarse s Z 20 Λ S')
    (i : Fin N) (hi : i ∈ S) :
    (((S.erase i).filter fun j => ∃ t ∈ Icc F.α F.θ,
      ‖(F.rel s Z i j t).1‖ ≤ 20*scRf N).card : ℝ) ≤ Λ := by
  refine le_trans ?_ (hcoarse.comp i (hsub hi))
  exact_mod_cast Finset.card_le_card (fun j hj => by
    obtain ⟨hj,hvisit⟩ := Finset.mem_filter.mp hj
    have hadj : (F.cgraph s Z 20).Adj i j :=
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨(Finset.ne_of_mem_erase hj).symm,Or.inl hvisit⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hadj.reachable⟩)

theorem arr_visit_degree (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf κ : ℝ) (hκ : 1≤κ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      N₀≤N → F.Setup (L.I.from' b) P Bs T pad Cf cf N →
      L.I.a ≤ L.I.b → L.T' ≤ F.θ →
      ∀ (Z : Config N) (S' S : Finset (Fin N)) (Λ : ℝ),
      S ⊆ S' → F.Coarse (L.I.from' b) Z 20 Λ S' → ∀ i ∈ S,
        (∀ j ∈ S, ∀ z ∈ Icc (F.E.ε N) (scRho N),
          Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j →
            (F.cgraph (L.I.from' b) Z 20).Adj i j) ∧
        (((S.erase i).filter fun j => ∃ t ∈ Icc F.α F.θ,
          ‖(F.rel (L.I.from' b) Z i j t).1‖ ≤ 20*scRf N).card : ℝ) ≤ Λ := by
  obtain ⟨N₀,hscales⟩ := arr_probe_scales Cf κ (zero_lt_one.trans_le hκ) Bs
  refine ⟨N₀,?_⟩
  intro F N L b hN h hab hT Z S' S Λ hsub hcoarse i hi
  refine ⟨?_,arr_visit_coarse_degree hsub hcoarse i hi⟩
  rintro j _ z hz ⟨hne,_,t,ht,hfine⟩
  let s := L.I.from' b
  have hb : s ≤ L.I.b := by
    cases b
    · exact hab
    · exact le_rfl
  have ht' : t ∈ Icc s F.θ := Icc_subset_Icc hb hT ht
  have hκρ := (hscales N hN h.two).2.2.1
  have he := (cap_pred_rel_errors s Z P Bs T pad Cf cf h i j t ht').1
  have hr : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hh := norm_sub_le (F.dz s Z i j t).1
    ((F.dz s Z i j t).1 - (F.rel s Z i j t).1)
  rw [sub_sub_cancel] at hh
  change ‖(F.dz s Z i j t).1‖ ≤ κ*z at hfine
  refine (SimpleGraph.fromRel_adj _ _ _).mpr
    ⟨hne,Or.inl ⟨t,⟨h.mem.1.trans ht'.1,ht'.2⟩,?_⟩⟩
  linarith [mul_le_mul_of_nonneg_left hz.2 (zero_le_one.trans hκ)]

end ChaosF.Proofs

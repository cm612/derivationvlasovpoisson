module
public import ChaosF.Section5.Proofs.MidEndpointRefGrid
public import ChaosF.Section5.Proofs.FutureComponentOmit
public import ChaosF.Section4.Proofs.FrameStepList

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical

theorem mid_endpoint_list {N : ℕ} (I : Step N) (Z : ℝ→Config N) (Sw Dy Dz : Finset (Fin N))
    (Λw Λr : ℝ) (M : ℕ) (hΛr : 0≤Λr) (hp : likelihoodScale N≤I.P)
    (hW : I.IsList Z Λw M Sw) (hDy : (Dy.card:ℝ)≤Λr*likelihoodScale N)
    (hDz : (Dz.card:ℝ)≤Λr*likelihoodScale N) :
    ∃ S₁⊆Sw,S₁⊆Dyᶜ ∧ S₁⊆Dzᶜ ∧ I.IsList Z (Λw+2*(M:ℝ)*Λr) M S₁ := by
  let D := Dy∪Dz
  have hD : (D.card:ℝ)≤2*Λr*I.P := by
    have hc : (D.card:ℝ)≤(Dy.card:ℝ)+Dz.card := by exact_mod_cast card_union_le Dy Dz
    exact (hc.trans (by linarith)).trans (mul_le_mul_of_nonneg_left hp (by positivity))
  obtain ⟨S₁,hS,hdis,hcard,hclose,havoid,hbound,hspeed⟩ := future_component_omit I Z Λw M Sw D hW
  refine ⟨S₁,hS,?_,?_,⟨hclose,havoid,hbound,hspeed,?_⟩⟩
  · intro i hi; exact mem_compl.mpr (fun h=>Finset.disjoint_left.mp hdis hi (mem_union_left _ h))
  · intro i hi; exact mem_compl.mpr (fun h=>Finset.disjoint_left.mp hdis hi (mem_union_right _ h))
  · exact (hcard.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD (by positivity)))).trans_eq (by ring)

theorem mid_central_tests_mono {N : ℕ} {χ : ℝ→ℝ} {Q : Piece} {E : Env} {A t : ℝ}
    {w : Config N} {aa : Fin N→Fin N→Phase} {𝒜 S : Finset (Fin N)} {Λ Λ' δ δ' : ℝ}
    (h : CentralTests χ Q E A t w aa 𝒜 S Λ δ) (hΛ : Λ≤Λ') (hδ : δ≤δ') :
    CentralTests χ Q E A t w aa 𝒜 S Λ' δ' :=
  ⟨fun i hi=>(h.degree i hi).trans hΛ,h.linear.trans hδ,h.theta.trans hδ,h.defect.trans hδ,
   h.rare.trans hδ,h.cubes.trans hδ,h.exceptional.trans hδ⟩

theorem mid_noncentral_tests_mono {N : ℕ} {Q : Piece} {E : Env} {A t : ℝ}
    {w : Config N} {aa : Fin N→Fin N→Phase} {S : Finset (Fin N)} {δ δ' : ℝ}
    (h : NoncentralTests Q E A t w aa S δ) (hδ : δ≤δ') :
    NoncentralTests Q E A t w aa S δ' := ⟨h.linear.trans hδ,h.positive.trans hδ⟩

end ChaosF.Proofs

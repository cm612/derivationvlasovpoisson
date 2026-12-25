module
public import ChaosF.Section5.Proofs.MidFrameScale
public import ChaosF.Section5.Proofs.MidEndpointList

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical

theorem mid_frame_list {N : ℕ} (I : Step N) (Z : ℝ→Config N) (S Da Dy Dz : Finset (Fin N))
    (Λm Λc : ℝ) (M : ℕ) (hΛc : 0≤Λc) (hp : likelihoodScale N≤I.P)
    (hS : I.IsList Z Λm M S) (hDa : (Da.card:ℝ)≤Λc*likelihoodScale N)
    (hDy : (Dy.card:ℝ)≤Λc*likelihoodScale N) (hDz : (Dz.card:ℝ)≤Λc*likelihoodScale N) :
    ∃ R⊆S,R⊆Daᶜ ∧ R⊆Dyᶜ ∧ R⊆Dzᶜ ∧ I.IsList Z (Λm+3*(M:ℝ)*Λc) M R := by
  let D := (Da∪Dy)∪Dz
  have hD : (D.card:ℝ)≤3*Λc*I.P := by
    have hc₁ : ((Da∪Dy).card:ℝ)≤(Da.card:ℝ)+Dy.card := by exact_mod_cast card_union_le Da Dy
    have hc₂ : (D.card:ℝ)≤((Da∪Dy).card:ℝ)+Dz.card := by exact_mod_cast card_union_le (Da∪Dy) Dz
    exact (show (D.card:ℝ)≤3*Λc*likelihoodScale N by linarith only [hc₁,hc₂,hDa,hDy,hDz]).trans (mul_le_mul_of_nonneg_left hp (by positivity))
  obtain ⟨R,hR,hdis,hcard,hclose,havoid,hbound,hspeed⟩ := future_component_omit I Z Λm M S D hS
  refine ⟨R,hR,?_,?_,?_,⟨hclose,havoid,hbound,hspeed,?_⟩⟩
  · intro i hi; exact mem_compl.mpr (fun h=>Finset.disjoint_left.mp hdis hi (mem_union_left _ (mem_union_left _ h)))
  · intro i hi; exact mem_compl.mpr (fun h=>Finset.disjoint_left.mp hdis hi (mem_union_left _ (mem_union_right _ h)))
  · intro i hi; exact mem_compl.mpr (fun h=>Finset.disjoint_left.mp hdis hi (mem_union_right _ h))
  · exact (hcard.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD (by positivity)))).trans_eq (by ring)

theorem mid_frame_scalar (W Pa Pb Yb Pra Prb B δc δm err : ℝ)
    (hW : W=Pa-Yb+B) (ha : |Pa-Pra|≤δc) (hb : |Pb-Prb|≤δc)
    (hm : |Pb-Yb|≤δm) (hB : |B|≤δc+err) :
    |W-(Pra-Prb)|≤3*δc+δm+err := by
  have he : W-(Pra-Prb)=((Pa-Pra)-(Pb-Prb))+(Pb-Yb)+B := by rw [hW]; ring
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ha hb)) hm)) hB).trans_eq (by ring))

end ChaosF.Proofs

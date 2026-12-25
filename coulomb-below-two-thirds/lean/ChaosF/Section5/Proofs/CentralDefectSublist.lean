module
public import ChaosF.Section5.Proofs.CentralDefectDelete

@[expose] public section
namespace ChaosF.Proofs
open Finset MeasureTheory Set Classical

theorem central_full_sublist_bound {N : ℕ} (μ : Measure Phase) (K : Phase→Phase→Phase→ℝ) (d W : Phase→Phase→ℝ)
    (U J G Dmax D₂ L M Dbudget : ℝ) (hU : 0≤U) (hJ : 0≤J) (hDmax : 0≤Dmax)
    (hd : ∀ x y,0≤d x y) (hW : ∀ x y,0≤W x y) (hWs : ∀ x y,W x y=W y x)
    (hK : ∀ x y z,|K x y z|≤U*d x z*W x y)
    (w : Config N) (R S : Finset (Fin N)) (hS : S⊆R) (hcard : (Sᶜ.card:ℝ)≤Dbudget)
    (hgeom : CentralDefectGeometry μ W d R J G Dmax D₂ w)
    (hdistinct : |centralDistinctTotal K R w|≤L)
    (hdiag : |centralOffSum R (fun i j=>K (w i) (w j) (w j))|≤M) :
    |centralFullTotal K S w|≤L+M+2*Dbudget*(U*Dmax*J) := by
  have hR : |centralFullTotal K R w|≤L+M := by
    rw [central_full_distinct_diag]
    exact (abs_add_le _ _).trans (add_le_add hdistinct hdiag)
  have hdel := central_full_delete K d W R S hS w U J Dmax hU hJ hDmax hd hW hWs hK hgeom.row hgeom.max
  have hsub : R\S⊆Sᶜ := fun i hi=>mem_compl.mpr (mem_sdiff.mp hi).2
  have hc : ((R\S).card:ℝ)≤Dbudget := (by exact_mod_cast Finset.card_le_card hsub : ((R\S).card:ℝ)≤(Sᶜ.card:ℝ)).trans hcard
  have hdel' := hdel.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity : 0≤U*Dmax*J))
  have he : centralFullTotal K S w=centralFullTotal K R w-(centralFullTotal K R w-centralFullTotal K S w) := by ring
  nth_rw 1 [he]
  exact (abs_sub _ _).trans (add_le_add hR hdel')

end ChaosF.Proofs

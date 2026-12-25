module
public import ChaosF.Section5.Proofs.CentralDefectGeomActual
public import ChaosF.Section5.Proofs.CentralOffSum

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset MeasureTheory Set Classical

theorem central_off_mono_nonneg {N : ℕ} (S T : Finset (Fin N)) (hST : S⊆T) (f : Fin N→Fin N→ℝ)
    (hf : ∀ i j,0≤f i j) : centralOffSum S f≤centralOffSum T f := by
  unfold centralOffSum
  exact (sum_le_sum (fun i _=>sum_le_sum_of_subset_of_nonneg (erase_subset_erase i hST)
    (fun j _ _=>hf i j))).trans (sum_le_sum_of_subset_of_nonneg hST (fun i _ _=>sum_nonneg fun j _=>hf i j))

/-- Combine the three omission lists without reducing the source
sets in the receiving rows. -/
theorem central_defect_common {N : ℕ} (Q : Piece) (I : Step N) (E : Env) (back : Bool) (M : Phase→Phase→Phase)
    (w : Config N) (μ : Measure Phase) (A Cf CM K δ : ℝ) (hK : 0≤K) (hell : 0<Q.ell)
    (hW : ∀ x y,0≤Q.I E N A I.b x y) (hV : ∀ x y,0≤visitGram μ N (Q.I E N A I.b) x y)
    (hDiag : ∀ x y,0≤centralDiagWeight Q E N A Cf CM I.b x y)
    (De Dv Dd : Finset (Fin N))
    (he : (De.card:ℝ)≤K*likelihoodScale N) (hv : (Dv.card:ℝ)≤K*likelihoodScale N)
    (hd : (Dd.card:ℝ)≤K*likelihoodScale N)
    (hdeg : ∀ i∈Deᶜ,((edges (coefA I E back M w) (Q.tc N) i).card:ℝ)≤K)
    (hsum : ∑ i∈Deᶜ,rowD (coefA I E back M w) Q.ell (Q.tc N) i≤K*(scH N/Q.ell^2+likelihoodScale N))
    (hrow : ∀ i,∑ j∈Dvᶜ.erase i,Q.I E N A I.b (w i) (w j)≤K*(1+Q.m N))
    (hgram : ∀ i∈Dvᶜ,∑ j∈Dvᶜ,visitGram μ N (Q.I E N A I.b) (w i) (w j)≤K*(Q.m N+Q.m N^2))
    (hdiag : ∑ i∈Ddᶜ,∑ j∈Ddᶜ.erase i,centralDiagWeight Q E N A Cf CM I.b (w i) (w j)≤δ) :
    ∃ D : Finset (Fin N),(D.card:ℝ)≤3*K*likelihoodScale N ∧
      CentralDefectGeometry μ (Q.I E N A I.b) (centralImpulseD Q I E back M) Dᶜ
        (K*(1+Q.m N)) (K*(Q.m N+Q.m N^2)) K (K^2*(scH N/Q.ell^2+likelihoodScale N)) w ∧
      ∀ S⊆Dᶜ, centralOffSum S (fun i j=>centralDiagWeight Q E N A Cf CM I.b (w i) (w j))≤δ := by
  let D := De∪Dv∪Dd
  have he' : Dᶜ⊆Deᶜ := by intro i hi; simp [D] at hi ⊢; exact hi.1
  have hv' : Dᶜ⊆Dvᶜ := by intro i hi; simp [D] at hi ⊢; exact hi.2.1
  have hd' : Dᶜ⊆Ddᶜ := by intro i hi; simp [D] at hi ⊢; exact hi.2.2
  have hcard : (D.card:ℝ)≤(De.card:ℝ)+(Dv.card:ℝ)+(Dd.card:ℝ) := by
    have hh := card_union_le (De∪Dv) Dd
    have hh' := card_union_le De Dv
    exact_mod_cast (hh.trans (add_le_add_left hh' _))
  refine ⟨D,by linarith only [hcard,he,hv,hd],?_,?_⟩
  · apply central_defect_geom_actual μ Q I E back M w Dᶜ A K hK hell
    · intro i _
      exact (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i hv') (fun j _ _=>hW _ _)).trans (hrow i)
    · intro i hi
      exact (sum_le_sum_of_subset_of_nonneg hv' (fun j _ _=>hV _ _)).trans (hgram i (hv' hi))
    · intro i hi; exact hdeg i (he' hi)
    · exact (sum_le_sum_of_subset_of_nonneg he' (fun i _ _=>(central_row_nonneg _ hell i).1)).trans hsum
  · intro S hS
    exact (central_off_mono_nonneg S Ddᶜ (hS.trans hd') _ (fun i j=>hDiag _ _)).trans hdiag

end ChaosF.Proofs

module
public import ChaosF.Section5.Proofs.VisitGramOmit
public import ChaosF.Section6.Proofs.CoarseClean

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal

/-- One symmetric normalized positive kernel controls both full rows
on retained receivers and columns from arbitrary sources. -/
theorem cur_receiver_rows {α : Type} [MeasurableSpace α]
    (a : ℝ) (ha : 0<a) :
    ∃ B : ℝ,0<B ∧ ∃ k N₀ : ℕ,∀ N≥N₀,2≤N →
      ∀ (μ : Measure α) [IsProbabilityMeasure μ] (U : α→α→ℝ),
      Measurable (Function.uncurry U) → (∀ x y,U x y=U y x) →
      (∀ x y,0≤U x y ∧ U x y≤1) → (∀ x,∫ y,U x y ∂μ≤1/N) →
      ∃ G : Set (Fin N→α),MeasurableSet G ∧
        (Measure.pi fun _ : Fin N=>μ) Gᶜ≤ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) ∧
        ∀ Z∈G,∃ D : Finset (Fin N),(D.card:ℝ)≤B*logScale N^k*likelihoodScale N ∧
          (∀ i∉D,∑ j∈Finset.univ.erase i,U (Z i) (Z j)≤B*logScale N^k) ∧
          ∀ j,∑ i∈Dᶜ.erase j,U (Z i) (Z j)≤B*logScale N^k := by
  obtain ⟨C,hC,k,N₀,hO⟩ := visit_gram_omit (α:=α) a 1 ha one_pos
  refine ⟨4*C,by positivity,k,N₀,?_⟩
  intro N hN h2 μ _ U hm hs hb hr
  obtain ⟨G,hGm,hGp,hG⟩ := hO N hN h2 μ U 1 one_pos hm hs hb (by simpa only [one_mul] using hr)
  refine ⟨G,hGm,hGp,?_⟩
  intro Z hZ
  obtain ⟨D,hD,hrow,_⟩ := hG Z hZ
  let J := 2*C*logScale N^k
  have hJ : 0<J := by unfold J; positivity [mid_logScale_one_le N h2]
  have hrow' (i : Fin N) : ∑ j∈Dᶜ.erase i,U (Z i) (Z j)≤J := (hrow i).trans_eq (by unfold J; ring)
  obtain ⟨D',hDD',hcard,hrows⟩ := coarse_full_rows (fun i j=>U (Z i) (Z j)) (fun _ _=>(hb _ _).1) (fun _ _=>hs _ _) D J hJ hrow'
  refine ⟨D',?_,?_,?_⟩
  · have hc : (D'.card:ℝ)≤2*(D.card:ℝ) := by exact_mod_cast hcard
    have hlog := mid_logScale_one_le N h2
    have hp : 0≤likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact hc.trans ((mul_le_mul_of_nonneg_left hD (by norm_num)).trans
      (by nlinarith [show 0≤C*logScale N^k*likelihoodScale N by positivity]))
  · intro i hi
    exact (hrows i hi).trans_eq (by unfold J; ring)
  · intro j
    have hsub : D'ᶜ.erase j⊆Dᶜ.erase j := Finset.erase_subset_erase _ (Finset.compl_subset_compl.mpr hDD')
    calc
      _ = ∑ i∈D'ᶜ.erase j,U (Z j) (Z i) := Finset.sum_congr rfl fun i _=>hs _ _
      _ ≤ ∑ i∈Dᶜ.erase j,U (Z j) (Z i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _=>(hb _ _).1)
      _ ≤ J := hrow' j
      _ ≤ _ := by unfold J; linarith

end ChaosF.Proofs

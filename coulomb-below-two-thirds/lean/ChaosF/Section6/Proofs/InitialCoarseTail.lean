module
public import ChaosF.Section6.Proofs.InitialColourBound

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The bound on the actual work over a good coarse list: signed selected
pairs and positive unselected work are controlled by separate matchings. -/
theorem initial_coarse_tail (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A)
    (H : InitialMatchingInput P Bs T pad Cf cf A)
    (m₁ m : ℕ) (L a : ℝ) (hL : 0 < L) (ha : 0 < a) :
    ∃ c C K : ℝ, 0 < c ∧ 0 < C ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N →
      F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (S : Finset (Fin N)),
      S ⊆ F.canon s Zh A m₁ → F.Coarse s Zh A (L*logScale N^m) S →
      ∀ t₁ t₂, s ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ →
      (Measure.pi fun l => F.offLaw N s (Zh l))
        {ξ | ((m₁+1:ℕ)^2:ℝ)*((N:ℝ)^(-c)*(likelihoodScale N*scTau N)
          + K*sStar2 F.E N*(a*likelihoodScale N)
          + 2*C*logScale N^2*(L*logScale N^m*initialBadBudget N)) <
          |F.Pi s (shift Zh ξ) (fun _ => 0) (Icc t₁ t₂) S|} ≤
      (2*((m₁+1:ℕ)^2:ℕ):ℝ≥0∞)*ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) := by
  classical
  obtain ⟨c,hc,N₁,hsel⟩ := initial_signed_tail P hP Bs T pad Cf cf A H L m a ha
  obtain ⟨C,K,hC,hK,N₂,habs⟩ := initial_abs_tail P hP Bs T pad Cf cf A hA
  obtain ⟨_,_,N₃,hnc⟩ := not_candidate_proof P hP Bs T pad Cf cf A hA
  obtain ⟨_,_,N₄,hoff⟩ := offset_density_proof P hP Bs T pad Cf cf
  refine ⟨c,C,K,hc,hC,hK,max (max N₁ N₂) (max N₃ N₄),?_⟩
  intro F N s hN h Zh S hS hcoarse t₁ t₂ ht₁ ht₁₂ ht₂
  let E := initialEdges (F:=F) s A Zh S
  let U := E.filter fun e => F.Selected s Zh e.1 e.2
  let V := E.filter fun e => ¬F.Selected s Zh e.1 e.2
  obtain ⟨n,M,hM,hMU,hMsum⟩ := initial_partition s A Zh S hS U (filter_subset _ _)
  obtain ⟨n',M',hM',hMV,hMsum'⟩ := initial_partition s A Zh S hS V (filter_subset _ _)
  let J := fun e : Fin N × Fin N => F.Jw s Zh (A+1) (F.hor N) e.1 e.2
  have hJ (e : Fin N × Fin N) : 0 ≤ J e := initial_J_nonneg ..
  let T₁ := (N:ℝ)^(-c)*(likelihoodScale N*scTau N)
  let T₂ := K*sStar2 F.E N*(a*likelihoodScale N)
  let T₃ := 2*C*logScale N^2*(L*logScale N^m*initialBadBudget N)
  let Ubad := fun d => {ξ | T₁ < |initialSigned F s t₁ t₂ Zh (M d) ξ|}
  let Vbad := fun d => {ξ | T₂ + 2*C*logScale N^2*∑ e, J (M' d e) ≤ initialAbs F s t₁ t₂ Zh (M' d) ξ}
  let μ := Measure.pi (fun l : Fin N => F.offLaw N s (Zh l))
  obtain ⟨_,hprob,hunit,_⟩ := hoff F N s (by omega) h
  letI (l : Fin N) : IsProbabilityMeasure (F.offLaw N s (Zh l)) := hprob _
  let D : Set (Fin N → Pos) := {ξ | ¬∀ l, ‖ξ l‖ ≤ 1}
  have hD : μ D = 0 := by
    have hu : ∀ᵐ ξ ∂μ, ∀ l, ‖ξ l‖ ≤ 1 := by
      rw [ae_all_iff]
      intro l
      have hmap := measurePreserving_eval (fun l : Fin N => F.offLaw N s (Zh l)) l
      rw [←ae_map_iff hmap.measurable.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const),hmap.map_eq,ae_iff]
      simpa only [not_le] using hunit (Zh l)
    exact ae_iff.mp hu
  have hUbad (d : Fin (m₁+1) × Fin (m₁+1)) : μ (Ubad d) ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) := by
    have hOK : F.MatchOk s A Zh S (M d) := by
      refine ⟨hM d,?_,?_,?_⟩
      · intro e
        have hx := initialEdges_mem s A Zh S (M d e) (mem_filter.mp (hMU d e)).1
        exact ⟨hx.1,hx.2.1⟩
      · intro e
        exact (initialEdges_mem s A Zh S (M d e) (mem_filter.mp (hMU d e)).1).2.2.2
      · intro e; exact (mem_filter.mp (hMU d e)).2
    exact hsel F N s (by omega) h Zh S hcoarse _ (M d) hOK t₁ t₂ ht₁ ht₁₂ ht₂
  have hVbad (d : Fin (m₁+1) × Fin (m₁+1)) : μ (Vbad d) ≤ ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) := by
    have hmem (e : Fin (n' d)) := initialEdges_mem s A Zh S (M' d e) (mem_filter.mp (hMV d e)).1
    have hh := habs F N s (by omega) h Zh _ (M' d) (hM' d)
      (fun e => (hmem e).2.2.2) (fun e => ⟨hcoarse.speed _ (hmem e).1,hcoarse.speed _ (hmem e).2.1⟩)
        t₁ t₂ ht₁ ht₁₂ ht₂ (a*likelihoodScale N)
    simpa only [μ,Vbad,T₂,J,neg_mul] using hh
  have hJtot : ∑ e∈V, J e ≤ L*logScale N^m*initialBadBudget N :=
    initial_unselected_cost_pred s A _ Zh S hcoarse V (filter_subset _ _) (fun e he => (mem_filter.mp he).2)
  have hJrow (d : Fin (m₁+1) × Fin (m₁+1)) : ∑ e, J (M' d e) ≤ L*logScale N^m*initialBadBudget N := by
    have hsum := single_le_sum (f := fun d => ∑ e, J (M' d e)) (fun d _ => sum_nonneg fun e _ => hJ _) (mem_univ d)
    exact hsum.trans (by rw [←hMsum']; exact hJtot)
  have hsub : {ξ | ((m₁+1:ℕ)^2:ℝ)*(T₁+T₂+T₃) <
      |F.Pi s (shift Zh ξ) (fun _ => 0) (Icc t₁ t₂) S|} ⊆ D ∪ ((⋃ d, Ubad d) ∪ (⋃ d, Vbad d)) := by
    intro ξ hξ
    by_contra! hh
    have hnotD : ξ ∉ D := fun hd => hh (mem_union_left _ hd)
    have hunit' : ∀ l, ‖ξ l‖ ≤ 1 := not_not.mp hnotD
    have hgoodU (d : Fin (m₁+1) × Fin (m₁+1)) : |initialSigned F s t₁ t₂ Zh (M d) ξ| ≤ T₁ :=
      le_of_not_gt (fun hd => hh (mem_union_right _ (mem_union_left _ (mem_iUnion.mpr ⟨d,hd⟩))))
    have hgoodV (d : Fin (m₁+1) × Fin (m₁+1)) : initialAbs F s t₁ t₂ Zh (M' d) ξ ≤ T₂ + T₃ := by
      have hd : initialAbs F s t₁ t₂ Zh (M' d) ξ < T₂+2*C*logScale N^2*∑ e, J (M' d e) :=
        lt_of_not_ge (fun hd => hh (mem_union_right _ (mem_union_right _ (mem_iUnion.mpr ⟨d,hd⟩))))
      exact hd.le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hJrow d) (show 0 ≤ 2*C*logScale N^2 by positivity)))
    let w := fun e : Fin N × Fin N => F.mult s (shift Zh ξ) e.1 e.2 * F.work s (shift Zh ξ) (Icc t₁ t₂) e.1 e.2
    have hp : F.Pi s (shift Zh ξ) (fun _ => 0) (Icc t₁ t₂) S = ∑ e∈E, w e :=
      initial_Pi_candidates s A Zh S ξ t₁ t₂ (fun i j hij hc =>
        (hnc F N s (by omega) h (shift Zh ξ) i j hij t₁ t₂ ht₁ ht₁₂ ht₂).2 Zh ξ hunit' rfl hc)
    have hsplit : ∑ e∈E, w e = (∑ e∈U, w e)+(∑ e∈V,w e) :=
      (sum_filter_add_sum_filter_not E (fun e => F.Selected s Zh e.1 e.2) w).symm
    have hU : |∑ e∈U,w e| ≤ ∑ d : Fin (m₁+1) × Fin (m₁+1), T₁ := by
      rw [hMsum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => hgoodU d)
    have hV : |∑ e∈V,w e| ≤ ∑ d : Fin (m₁+1) × Fin (m₁+1), (T₂+T₃) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hMsum' (fun e => |w e|)]
      exact sum_le_sum fun d _ => hgoodV d
    have hb := (abs_add_le (∑ e∈U,w e) (∑ e∈V,w e)).trans (add_le_add hU hV)
    rw [←hsplit,←hp] at hb
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at hb
    have hξ' : ((m₁+1:ℕ)^2:ℝ)*(T₁+T₂+T₃) < |F.Pi s (shift Zh ξ) (fun _ => 0) (Icc t₁ t₂) S| := hξ
    push_cast at hξ' hb
    nlinarith [hb]
  have hbound := initial_union_bound μ _ Ubad Vbad D hD _ hUbad hVbad hsub
  simpa [Fintype.card_prod,Fintype.card_fin,pow_two,T₁,T₂,T₃] using hbound
end ChaosF.Proofs

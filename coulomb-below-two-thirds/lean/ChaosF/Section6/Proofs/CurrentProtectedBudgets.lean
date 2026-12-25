module
public import ChaosF.Section6.Proofs.CurrentProtectedEdges
public import ChaosF.Section6.Proofs.CurrentDirectedBudget
public import ChaosF.Section6.Proofs.CurrentTcurExtension
public import ChaosF.Section6.Proofs.CurrentSignedVisitEvent

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical

set_option maxHeartbeats 750000 in
/-- The absolute-moment shift price on unordered protected visits
uses the full directed receiver budget with no factor of degree. -/
theorem current_protected_shift_budget {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ→ℝ) (Zh : Config N) (S : Finset (Fin N))
    (A : ℝ) (hA : 20≤A) (m : ℕ) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hh : 0<L.I.h) (hpad : L.I.h≤pad/2) (hS : S⊆F.canon L.I.a Zh (A+4) m)
    (W : ℝ)
    (hW : ∑ a∈currentRedEdges Zh Finset.univ (currentCoarseAdj F (N:=N) L.I.a (A+4))
      (currentEncounter F L (7*scRf N) (logScale N^2) Cf) (fun z=>‖z.2‖≤logScale N^2) m,
      (charge N/scRf N^2)*sSup ((fun t=>‖Tcur F L χ Zh a.1 a.2 t‖) '' Icc L.I.a L.I.b)≤W)
    (hχ : RadialCutoff χ) :
    ∑ a∈currentVisitEdges (F:=F) L Zh S,
      (charge N/scRf N^2)*(sSup ((fun t=>‖Tcur F L χ Zh a.1 a.2 t‖) '' Icc L.I.a L.I.b)+
        sSup ((fun t=>‖Tcur F L χ Zh a.2 a.1 t‖) '' Icc L.I.a L.I.b))≤W := by
  let E := currentVisitEdges (F:=F) L Zh S
  let R := currentRedEdges Zh Finset.univ (currentCoarseAdj F (N:=N) L.I.a (A+4))
      (currentEncounter F L (7*scRf N) (logScale N^2) Cf) (fun z=>‖z.2‖≤logScale N^2) m
  let w := fun a : Fin N×Fin N=>(charge N/scRf N^2)*sSup ((fun t=>‖Tcur F L χ Zh a.1 a.2 t‖) '' Icc L.I.a L.I.b)
  have hE (a : Fin N×Fin N) (ha : a∈E) :=
    Finset.mem_filter.mp ha
  have hA' : ∀ a∈E,a∈R ∧ (a.2,a.1)∈R := by
    intro a ha
    have hm := Finset.mem_product.mp (hE a ha).1
    obtain ⟨hlt,hv⟩ := (hE a ha).2
    exact ⟨current_protected_edge_mem L Zh S A hA m P Bs T pad Cf cf Λ hF hL hh hpad hS
        a.1 a.2 hm.1 hm.2 (ne_of_lt hlt) hv,
      current_protected_edge_mem L Zh S A hA m P Bs T pad Cf cf Λ hF hL hh hpad hS
        a.2 a.1 hm.2 hm.1 (ne_of_gt hlt) (current_visit_symm L Zh a.1 a.2 hv)⟩
  have hw : ∀ a∈R,0≤w a := by
    intro a _
    unfold w
    refine mul_nonneg (by unfold charge; positivity) ?_
    obtain ⟨g,hg,hEq⟩ := current_tcur_extension F L χ hχ Zh a.1 a.2 hF.env hF.two
      (hF.ok.start.trans hL.start) (hL.suffix.trans (hL.stop.trans hF.ok.stop)) hL.order
    have hImg : (fun t=>‖Tcur F L χ Zh a.1 a.2 t‖) '' Icc L.I.a L.I.b =
        (fun t=>‖g t‖) '' Icc L.I.a L.I.b := by
      apply Set.image_congr
      intro t ht
      rw [(hEq t ht).1]
    rw [hImg]
    have hBd := ((isCompact_Icc (a:=L.I.a) (b:=L.I.b)).image (hg.continuous.norm)).bddAbove
    exact (norm_nonneg (g L.I.a)).trans (le_csSup hBd ⟨L.I.a,⟨le_rfl,hL.order⟩,rfl⟩)
  have H := (current_directed_upper_bound E R (fun a ha=>(hE a ha).2.1) hA' w hw).trans hW
  refine le_trans ?_ H
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro a _
  unfold w
  ring

/-- The sharp J event on the protected visit list: each row can pay
only m visits, even though the ambient array has N entries. -/
theorem current_protected_J_budget {F : Pred} {N : ℕ} (L : Restart N) (Zh : Config N)
    (S : Finset (Fin N)) (A : ℝ) (hA : 20≤A) (m : ℕ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hS : S⊆F.canon L.I.a Zh (A+4) m)
    (hR : 0<scRf N) (hpad : scTau N≤pad/2) (hτ : Cf*scTau N^2≤1/8)
    (W : ℝ) (hW : (∀ i∈S,∑ j∈S.erase i,currentJ F L 7 (Zh i) (Zh j)≤56*(m:ℝ)*jStar N)→
        ∑ i∈S,∑ j∈S.erase i,currentJ F L 7 (Zh i) (Zh j)≤W) :
    ∑ a∈currentVisitEdges (F:=F) L Zh S,F.Jw L.I.a Zh 7 (Icc L.I.a L.I.b) a.1 a.2≤W := by
  let f := fun i j=> currentJ F L 7 (Zh i) (Zh j)
  have hf (i j : Fin N) : 0≤f i j := currentJ_nonneg F L 7 _ _
  have hzero (i j : Fin N) (hv : ¬currentVisit (F:=F) L Zh i j) : f i j=0 := by
    unfold f
    rw [←currentJ_eq L 7 Zh i j]
    unfold Pred.Jw
    have he : (∫ t in Icc L.I.a L.I.b,if ‖(F.rel L.I.a Zh i j t).1‖≤7*scRf N then
        min 1 ‖(F.rel L.I.a Zh i j F.α).2‖ else 0) = (∫ _ : ℝ in Icc L.I.a L.I.b,(0:ℝ)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact if_neg (fun h=>hv ⟨t,ht,h⟩)
    rw [he,integral_zero,mul_zero]
  have hr (i : Fin N) (hi : i∈S) : ∑ j∈S.erase i,f i j≤56*(m:ℝ)*jStar N := by
    let E := (S.erase i).filter (fun j=>currentVisit (F:=F) L Zh i j)
    have hEq : ∑ j∈E,f i j=∑ j∈S.erase i,f i j := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hn
      exact hzero i j (fun h=>hn (Finset.mem_filter.mpr ⟨hj,h⟩))
    rw [←hEq]
    have hcard := current_protected_visit_degree L Zh S A hA m hR Λ hL hS i hi
    have hnon : 0≤56*jStar N := by unfold jStar charge scRho scRf powScale; positivity
    calc
      _ ≤ ∑ j∈E,56*jStar N := Finset.sum_le_sum fun j _=>currentJ_cap L P Bs T pad Cf cf Λ hF hL hpad hτ _ _
      _ = (E.card:ℝ)*(56*jStar N) := by simp
      _ ≤ (m:ℝ)*(56*jStar N) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnon
      _ = _ := by ring
  refine le_trans ?_ (hW hr)
  simp_rw [currentJ_eq]
  let E := currentVisitEdges (F:=F) L Zh S
  let E' := (S.product S).filter (fun a=>a.1≠a.2)
  have hs : E⊆E' := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,ne_of_lt (Finset.mem_filter.mp ha).2.1⟩
  have H := Finset.sum_le_sum_of_subset_of_nonneg hs (fun a _ _=>hf a.1 a.2)
  refine H.trans_eq ?_
  simp only [E',Finset.sum_filter]
  calc
    _ = ∑ i∈S,∑ j∈S,if i≠j then f i j else 0 :=
      Finset.sum_product S S (fun a : Fin N×Fin N=>if a.1≠a.2 then f a.1 a.2 else 0)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [←Finset.sum_filter]
      change ∑ j∈S.filter (fun j=>i≠j),f i j=∑ j∈S.erase i,f i j
      congr 1
      ext j
      simp [ne_comm,and_comm]

end ChaosF.Proofs

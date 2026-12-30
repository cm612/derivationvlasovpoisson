module
public import ChaosF.Section7.Proofs.HatMatrixLocalData
public import ChaosF.Section7.Proofs.HatTestsVisitGeometry

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000 in
/-- Hatted coarse survivors give both the mask for every orientation
and the translated fine degree without using physical-array
independence or the ordinary fine event. -/
theorem hat_matrix_coarse_mask_degree (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ Cc Cl : ℝ) (mc ml : ℕ) (hκ : 0<κ) (χ : ℝ→ℝ) :
    ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N), N₀≤N→
      F.Setup L.I.a P Bs T pad Cf cf N→OutRestart P F L (Cl*logScale N^ml)→
      ∀ (Zh : Config N) (ξ : Fin N→Pos), (∀ i,‖ξ i‖≤1)→
      ∀ S' : Finset (Fin N),F.Coarse L.I.a Zh 20 (Cc*logScale N^mc) S'→
      ∀ S⊆S',∀ z∈Icc (F.E.ε N) (scRho N),
        (∀ i∈S,(((S.erase i).filter (Fine F L false (shift Zh ξ) (hatMatrixY F L χ (Zh,ξ)) κ z (Icc L.I.b L.T') i)).card:ℝ)≤Cc*logScale N^mc) ∧
        (∀ i∈S,∀ j∈S,Fine F L false (shift Zh ξ) (hatMatrixY F L χ (Zh,ξ)) κ z (Icc L.I.b L.T') i j→
          hatMatrixMask F L ((250000/gz 2 N)*(Cc*logScale N^mc)) i j Zh ∧
          hatMatrixMask F L ((250000/gz 2 N)*(Cc*logScale N^mc)) j i Zh) := by
  by_cases hCf : 0≤Cf
  swap
  · exact ⟨0,fun F N L _ hF=>False.elim (hCf hF.env.data.C_pos.le)⟩
  by_cases hpad : 0<pad
  swap
  · exact ⟨0,fun F N L _ hF=>False.elim (hpad hF.env.data.pad_pos)⟩
  obtain ⟨N₁,H₁⟩ := cur_shift_launch_scales Cf pad hpad Bs
  obtain ⟨N₂,H₂⟩ := signed_incr_absolute_scales
  obtain ⟨N₃,H₃⟩ := hat_tests_outer_budgets Cf κ 1 Cc hCf hκ Bs mc
  refine ⟨N₁+N₂+N₃,?_⟩
  intro F N L hN hF hOut Zh ξ hξ S' hCo S hS z hz
  obtain ⟨_,_,_,hexp,_,_,hs,_,hRbf,_,_,_,_,_,hf,hy,hu,_,_⟩ := H₁ N (by omega) F.E.β hF.env.beta
  have hΓ := (H₂ N (by omega) hF.two).2.1
  obtain ⟨hK₀,_,hrho,_,hshift,hshiftR,hshiftV,_⟩ := H₃ N (by omega) hF.two L hOut.2.1
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide) hF.two)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hz₀ : 0≤z := (Real.rpow_nonneg hn.le _).trans hz.1
  have hs' : 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/2 := hs.trans (by linarith [show 0≤scBf N by exact Real.rpow_nonneg hn.le _])
  have hrR : 2*(κ*z)≤scRf N/2 := by
    linarith only [mul_le_mul_of_nonneg_left hz.2 (show 0≤2*κ by positivity),hrho,show 2*(κ*z)=2*κ*z by ring]
  let C := Cc*logScale N^mc
  let K₀ := (250000/gz 2 N)*C
  have hmask (i : Fin N) (hi : i∈S) (j : Fin N) (hj : j∈S)
      (h : Fine F L false (shift Zh ξ) (hatMatrixY F L χ (Zh,ξ)) κ z (Icc L.I.b L.T') i j) :
      hatMatrixMask F L K₀ i j Zh :=
    hat_matrix_mask_of_coarse L P hP Bs T pad Cf cf 20 C hF hOut.1 hexp hR hτ hf hy hu hs' hRbf
      Zh ξ hξ S' hCo i j (hS hi) (hS hj) h.2.1
  refine ⟨?_, fun i hi j hj h=>⟨hmask i hi j hj h,hmask j hj i hi
    ((hat_tests_fine_symm (F:=F) L χ Zh (shift Zh ξ) κ z i j (Icc L.I.b L.T')).1 h)⟩⟩
  intro i hi
  have hsub : (S.erase i).filter (Fine F L false (shift Zh ξ) (hatMatrixY F L χ (Zh,ξ)) κ z (Icc L.I.b L.T') i)⊆
      F.ccomp L.I.a Zh 20 i := by
    intro j hj
    obtain ⟨hj,hvisit⟩ := Finset.mem_filter.mp hj
    have hAdj := hat_tests_fine_coarse_adj L χ P hP Bs T pad Cf cf hF hOut.1 hOut.2.1 Zh ξ hξ
      hexp hR hτ hΓ hshift hshiftR hshiftV hs' hRbf K₀ κ z hK₀ hκ.le hz₀ hrR i j
      (hmask i hi j (Finset.mem_of_mem_erase hj) hvisit).1 hvisit
    exact (coarse_comp_mem L.I.a Zh 20 i j).mpr hAdj.reachable
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hCo.comp i (hS hi))

end ChaosF.Proofs

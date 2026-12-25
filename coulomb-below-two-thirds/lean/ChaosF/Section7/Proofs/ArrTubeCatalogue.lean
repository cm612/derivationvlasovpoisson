module

public import ChaosF.Section7.Proofs.ArrTubeCover

/-! # Simultaneous catalogue for arbitrary windows at fixed radius and speed -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 MeasureTheory Classical
open scoped ENNReal

theorem arr_tube_catalogue (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ),
      N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ y u : ℝ, scRf N ≤ y → y ≤ N → y / scTau N ≤ u →
      ∃ G : Finset (Set Phase), G.card ≤ N^198 ∧
        (∀ U ∈ G, MeasurableSet U ∧ RepulsiveChaos.markLaw F.E.f s U ≤
          ENNReal.ofReal (C * logScale N ^ 2 * arr_tube_vol N y u)) ∧
        ∀ W : arr_Window, W.Valid F N → ∃ U ∈ G, ∀ z, arr_Window.Bounded N z →
          ∀ v, (v ≤ u ∨ 1 ≤ u) → W.Hit F.E s y v z → z ∈ U := by
  obtain ⟨A,hA,n,hcover⟩ := arr_tube_cover P Bs T pad Cf cf
  obtain ⟨n',hsetup⟩ := arr_window_setup P Bs T pad Cf cf
  refine ⟨A,hA,n+n',?_⟩
  intro F N s hN h y u hy hyN hu
  choose U hU hm hhit using hcover F N s (by omega) h y u hy hu
  refine ⟨insert ∅ ((arr_codes N).image U),?_,?_,?_⟩
  · have hn := h.two
    have hp : 1 ≤ N^197 := one_le_pow₀ (by omega)
    refine (Finset.card_insert_le _ _).trans ?_
    have hk := Finset.card_image_le (f:=U) (s:=arr_codes N)
    have h₁ := hk.trans (arr_codes_card hn)
    rw [show N^198 = N^197*N by rw [← pow_succ]]
    exact le_trans (by omega : _ ≤ N^197*2) (Nat.mul_le_mul_left _ hn)
  · intro V hV
    rcases Finset.mem_insert.mp hV with rfl|hi
    · exact ⟨MeasurableSet.empty,by simp⟩
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨hU g,hm g⟩
  intro W hv
  by_cases he : ∃ v, W.Live F N s y v
  · obtain ⟨v,hl⟩ := he
    obtain ⟨g,hg,hw⟩ := arr_window_code (hsetup N (by omega) F s h) hyN hl
    exact ⟨U g,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hg),hhit g W hv hw⟩
  exact ⟨∅,Finset.mem_insert_self _ _,fun z hz v _ hit => (he ⟨v,hv,z,hz,hit⟩).elim⟩

end ChaosF.Proofs

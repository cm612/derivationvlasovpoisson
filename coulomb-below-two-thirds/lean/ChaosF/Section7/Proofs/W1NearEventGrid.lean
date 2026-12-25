module
public import ChaosF.Section7.Proofs.W1NearEvent

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical

abbrev W1NearGrid (K : ℕ) := Bool × (W1NearIndex K × W1NearIndex K)

theorem w1_near_grid_card (N K : ℕ) (hN : 200≤N) (hK : (K:ℝ)≤5*Real.log N+2) :
    (Fintype.card (W1NearGrid K):ℝ)≤(N:ℝ)^9 ∧
    (Fintype.card (W1NearGrid K):ℝ)≤8192*(Real.log N)^4 := by
  have h := w1_near_grid_size N K hN hK
  have hcard : (Fintype.card (W1NearGrid K):ℝ)=2*((K:ℝ)+1)^4 := by
    simp [W1NearGrid,W1NearIndex,Fintype.card_prod]
    ring
  rwa [hcard]

/-- Uniform catalogue event over the common finite dyadic grid. -/
def w1NearCatTest {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (K : ℕ) (s A : ℝ) (e f : W1NearIndex K) (O : Finset (Fin N)) : Prop :=
  ∀ W : arr_Window,W.Valid F N→
    let y := w1NearY N K e
    let u := w1NearU N K e
    let v := w1NearV F L K f
    let w := w1NearW F L K f
    (((Finset.univ\O).filter fun i=>arr_Window.Bounded N (Z i) ∧ W.Hit F.E (L.I.from' back) y u (Z i)).card:ℝ)≤
      A*(1+N*arr_tube_vol N y u) ∧
    ∀ k : ℕ,∀ M : Fin k→Fin 2→Fin N,Function.Injective (Function.uncurry M)→
      (∀ j,arr_Window.Bounded N (Z (M j 0)) ∧ W.Hit F.E (L.I.from' back) y u (Z (M j 0)) ∧
        w1NearPast F (L.I.from' back) s (s+L.I.h) v w (Z (M j 0)) (Z (M j 1)) ∧ ∀ i,M j i∉O)→
      (k:ℝ)≤A*(1+(N:ℝ)^2*arr_tube_vol N y u*L.I.h*v^2*(w*min 1 (w^3)))

theorem w1_near_cat_mono {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (K : ℕ) (s A : ℝ) (e f : W1NearIndex K) (D O : Finset (Fin N)) (hD : D⊆O)
    (h : w1NearCatTest F L back Z K s A e f D) :
    w1NearCatTest F L back Z K s A e f O := by
  intro W hW
  obtain ⟨hrow,hpair⟩ := h W hW
  refine ⟨?_ ,?_⟩
  · exact (by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
        (show Finset.univ\O⊆Finset.univ\D from fun i hi=>Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hd=>(Finset.mem_sdiff.mp hi).2 (hD hd)⟩)) : (↑(#((Finset.univ\O).filter fun i=>
          arr_Window.Bounded N (Z i) ∧ W.Hit F.E (L.I.from' back) (w1NearY N K e) (w1NearU N K e) (Z i))):ℝ)≤_).trans hrow
  · intro k M hM hp
    exact hpair k M hM (fun j=>⟨(hp j).1,(hp j).2.1,(hp j).2.2.1,fun i hi=>(hp j).2.2.2 i (hD hi)⟩)

set_option maxHeartbeats 750000 in
theorem w1_near_cat_grid (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf a : ℝ) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool) (K : ℕ) (s : ℝ),
      N₀≤N→F.Setup (L.I.from' back) P Bs T pad Cf cf N→(K:ℝ)≤5*Real.log N+2→
      F.α≤s→s+L.I.h≤F.α+scTau N→0<L.I.h→0<dPlus L.I.h N→0<F.E.ε N→
      ∃ G : Set (Config N),SampleGood a 1 (productLaw F.E.f (L.I.from' back) N) G ∧
        ∀ Z∈G,∃ O : Finset (Fin N),(O.card:ℝ)≤8192*C*logScale N^7*likelihoodScale N ∧
          ∀ e f : W1NearIndex K,w1NearCatTest F L back Z K s (C*logScale N^3) e f O := by
  obtain ⟨C,hC,N₁,hone⟩ := w1_near_catalogue_one P hP Bs T pad Cf cf (a+1) (by linarith)
  obtain ⟨N₂,hcombine⟩ := arr_grid_combine a 9
  refine ⟨C,hC,N₁+N₂+200,?_⟩
  intro F N L back K s hN hF hK hs hsend hh hdp hε
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn2 : (2:ℝ)≤N := by exact_mod_cast (show 2≤N by omega)
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hR2 : scRf N≤2 := (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])).trans (by norm_num)
  let Q := fun e : W1NearGrid K=>fun Z O=>w1NearCatTest F L back Z K s (C*logScale N^3) e.2.1 e.2.2 O
  have hcard := w1_near_grid_card N K (by omega) hK
  have hc : ∀ e∈(Finset.univ : Finset (W1NearGrid K)),
      ∃ G : Set (Config N),SampleGood (a+1) 1 (productLaw F.E.f (L.I.from' back) N) G ∧
        ∀ Z∈G,∃ O : Finset (Fin N),(O.card:ℝ)≤C*logScale N^3*likelihoodScale N ∧ Q e Z O := by
    intro e he
    obtain ⟨hy,hy2,hu,hyu,_⟩ := w1_near_yu_valid e.2.1 hR hR2 hτ
    obtain ⟨hv,hw,_,hvw⟩ := w1_near_vw_valid F L e.2.2 hε hh hdp
    obtain ⟨G,hG,hout⟩ := hone F N (L.I.from' back) s (s+L.I.h)
      (w1NearY N K e.2.1) (w1NearU N K e.2.1) (w1NearV F L K e.2.2) (w1NearW F L K e.2.2)
      (by omega) hF hy (hy2.trans hn2) ((div_le_iff₀ hτ).mpr (by nlinarith only [hyu])) hs
      (by linarith) hsend hv hw (by linarith only [hvw,show s+L.I.h-s=L.I.h by ring])
    refine ⟨G,hG,?_⟩
    intro Z hZ
    obtain ⟨O,hO,h⟩ := hout Z hZ
    have ht : s+L.I.h-s=L.I.h := by ring
    rw [ht] at h
    exact ⟨O,hO,h⟩
  obtain ⟨G,hG,hout⟩ := hcombine N (by omega) (W1NearGrid K) Finset.univ
    (by simpa only [Finset.card_univ] using hcard.1) _ (C*logScale N^3*likelihoodScale N) Q hc
  refine ⟨G,hG,?_⟩
  intro Z hZ
  obtain ⟨O,hO,h⟩ := hout Z hZ
  have hlog : 0≤Real.log N := Real.log_nonneg hn1
  have hLog : 1≤logScale N := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  have hLog0 : 0≤logScale N := zero_le_one.trans hLog
  have hlog' : Real.log N≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_le_log hn (by linarith)
  have hcard' : (Fintype.card (W1NearGrid K):ℝ)≤8192*logScale N^4 :=
    hcard.2.trans (by gcongr)
  refine ⟨O,hO.trans ((mul_le_mul_of_nonneg_right (by simpa only [Finset.card_univ] using hcard') (by unfold likelihoodScale; positivity)).trans_eq (by ring)),?_⟩
  intro e f
  obtain ⟨D,hD,hQ⟩ := h (false,e,f) (Finset.mem_univ _)
  exact w1_near_cat_mono F L back Z K s _ e f D O hD hQ

end ChaosF.Proofs

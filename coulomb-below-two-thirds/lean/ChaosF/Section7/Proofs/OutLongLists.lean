module

public import ChaosF.Section7.Proofs.OutLongEvent
public import ChaosF.Section7.Proofs.OutLongProduct
public import ChaosF.Section7.Proofs.OutLongInherit
public import ChaosF.Section7.Proofs.OutAuxInherit
public import ChaosF.Section7.Proofs.OutInnerStepList

/-! # Lists on the auxiliary intervals and the full outer steps -/

@[expose] public section
namespace ChaosF.Proofs
open Set S7 Classical

theorem out_aux_lists (hInner : out_Input_inner_step_list)
    (hNear : ContactNearPricesInput) (hSmall : out_Input_small_pair_tests)
    (hGap : out_Input_gap_tests) (hFar : out_Input_far_impulse_test)
    (hContacts : out_Input_long_contacts) (hPair : out_Input_small_pair_exterior) :
    out_Input_aux_lists := by
  intro χ hχ T pad Cf cf a ha r hr
  obtain ⟨c₀,C₀,_,hC₀,m₀,l₀,t₀,n₀,hinner⟩ := hInner χ hχ T pad Cf cf (a+1) (by linarith) r hr
  obtain ⟨c,B,hc,hB,m,n₁,hin⟩ := out_aux_inherit T pad Cf cf C₀ hC₀ m₀ l₀
  obtain ⟨c',C,hc',hC,k,l,t,n₂,hev⟩ := out_long_event hContacts hPair χ hχ T pad Cf cf
    (a+1) (by linarith) r hr (out_long_product hNear hSmall hGap hFar χ hχ T pad Cf cf) c B hc hB m
  refine ⟨c',C,hc',hC,k,l,max t₀ t + 1,n₀+n₁+n₂,?_⟩
  intro E hE he N hn hN
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp1 : 1 ≤ likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  obtain ⟨𝒯,G,hcard,hgood,hQ⟩ := tested_and_proof hN (a:=a) le_rfl
    (hinner E hE he N (by omega) hN) (hev E hE he N (by omega) hN) hp1
  refine ⟨𝒯,G,hcard,hgood,?_⟩
  intro te hte Z hZ hpass R hR jo hjo i hi
  obtain ⟨hshort,hlong⟩ := hQ te hte Z hZ hpass
  specialize hlong R hR jo
  obtain ⟨J,hJ⟩ := hin E hE he N (by omega) hN Z hZ R te jo i (he ▸ hte) hjo hi
    (fun J I h => ⟨(hlong J I h).1,(hlong J I h).2.1⟩) χ c₀ (hshort R hR)
  have ho : jo < nSteps (outerLen E.T N) te := by rwa [he]
  obtain ⟨hJ',S₁,S₀,hlist⟩ := (hlong J _ (IsLong.aux i ho hi)).2.2 hJ
  exact ⟨J,S₁,S₀,hJ',hlist⟩

theorem out_long_lists (hAux : out_Input_aux_lists)
    (hNear : ContactNearPricesInput) (hSmall : out_Input_small_pair_tests)
    (hGap : out_Input_gap_tests) (hFar : out_Input_far_impulse_test)
    (hContacts : out_Input_long_contacts) (hPair : out_Input_small_pair_exterior) :
    out_Input_long_lists := by
  intro χ hχ T pad Cf cf a ha r hr
  obtain ⟨c₀,C₀,_,hC₀,m₀,l₀,t₀,n₀,hinner⟩ := hAux χ hχ T pad Cf cf (a+1) (by linarith) r hr
  obtain ⟨c,B,hc,hB,m,n₁,hin⟩ := out_long_inherit out_inherited_set T pad Cf cf C₀ hC₀ m₀ l₀
  obtain ⟨c',C,hc',hC,k,l,t,n₂,hev⟩ := out_long_event hContacts hPair χ hχ T pad Cf cf
    (a+1) (by linarith) r hr (out_long_product hNear hSmall hGap hFar χ hχ T pad Cf cf) c B hc hB m
  refine ⟨c',C,hc',hC,k,l,max t₀ t + 1,n₀+n₁+n₂,?_⟩
  intro E hE he N hn hN
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp1 : 1 ≤ likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  obtain ⟨𝒯,G,hcard,hgood,hQ⟩ := tested_and_proof hN (a:=a) le_rfl
    (hinner E hE he N (by omega) hN) (hev E hE he N (by omega) hN) hp1
  refine ⟨𝒯,G,hcard,hgood,?_⟩
  intro te hte Z hZ hpass R hR jo hjo
  obtain ⟨hshort,hlong⟩ := hQ te hte Z hZ hpass
  specialize hlong R hR jo
  obtain ⟨J,hJ⟩ := hin E hE he N (by omega) hN Z hZ R te jo hjo
    (fun J I h => ⟨(hlong J I h).1,(hlong J I h).2.1⟩) χ c₀ (hshort R hR jo hjo)
  have ho : jo < nSteps (outerLen E.T N) te := by rwa [he]
  obtain ⟨hJ',S₁,S₀,hlist⟩ := (hlong J _ (IsLong.outer ho)).2.2 hJ
  exact ⟨J,S₁,S₀,hJ',hlist⟩

end ChaosF.Proofs

module

public import ChaosF.Section7.Proofs.PthCompareClaims

@[expose] public section

namespace ChaosF.Proofs

open S6 S7

variable {N : ℕ} {F : Pred} {L : Restart N} {Z : ℝ → Config N} {U : Fin N → ℝ → Pos}
  {κ K c' Λ c : ℝ} {S₀ S : Finset (Fin N)}

lemma pth_available_split {Q R : pth_claim}
    (h : pth_available (pth_together Q R) F L Z U κ K c' Λ c S₀ S) :
    pth_available Q F L Z U κ K c' Λ c S₀ S ∧ pth_available R F L Z U κ K c' Λ c S₀ S := by
  obtain ⟨_,_,_,hd,hc,⟨_,_,ha,hb,he,hQ⟩,⟨_,_,hi,hj,hk,hR⟩⟩ := h
  exact ⟨⟨_,_,ha,hb.trans hd,hc.trans he,hQ⟩,⟨_,_,hi,hj.trans hd,hc.trans hk,hR⟩⟩

structure pth_comparison (F : Pred) (L : Restart N) (Z : ℝ → Config N) (U : Fin N → ℝ → Pos)
    (κ K c' Λ c : ℝ) (S₀ S : Finset (Fin N)) : Prop where
  path_diff : pth_available pth_need_path_diff F L Z U κ K c' Λ c S₀ S
  work_diff : pth_available pth_need_work_diff F L Z U κ K c' Λ c S₀ S
  coef_change : pth_available pth_need_coef_change F L Z U κ K c' Λ c S₀ S
  large_displacement : pth_available pth_need_large_displacement F L Z U κ K c' Λ c S₀ S
  omitted_suffix : pth_available pth_need_omitted_suffix F L Z U κ K c' Λ c S₀ S
  omitted_step : pth_available pth_need_omitted_step F L Z U κ K c' Λ c S₀ S
  propagation : pth_available pth_need_propagation F L Z U κ K c' Λ c S₀ S
  step_regular : pth_available pth_need_step_regular F L Z U κ K c' Λ c S₀ S
  suffix_regular : pth_available pth_need_suffix_regular F L Z U κ K c' Λ c S₀ S
  direct_pair : pth_available pth_need_direct_pair F L Z U κ K c' Λ c S₀ S
  marker_excess : pth_available pth_need_marker_excess F L Z U κ K c' Λ c S₀ S
  mult_excess : pth_available pth_need_mult_excess F L Z U κ K c' Λ c S₀ S

theorem pth_compare_unpack (h : pth_compare_claims F L Z U κ K c' Λ c S₀ S) :
    pth_comparison F L Z U κ K c' Λ c S₀ S := by
  obtain ⟨ha,hb⟩ := h
  obtain ⟨haa,hab⟩ := pth_available_split ha
  obtain ⟨haaa,haab⟩ := pth_available_split haa
  obtain ⟨haaba,haabb⟩ := pth_available_split haab
  obtain ⟨haba,habb⟩ := pth_available_split hab
  obtain ⟨habba,habbb⟩ := pth_available_split habb
  obtain ⟨hba,hbb⟩ := pth_available_split hb
  obtain ⟨hbaa,hbab⟩ := pth_available_split hba
  obtain ⟨hbaba,hbabb⟩ := pth_available_split hbab
  obtain ⟨hbba,hbbb⟩ := pth_available_split hbb
  obtain ⟨hbbba,hbbbb⟩ := pth_available_split hbbb
  exact ⟨haaa,haaba,haabb,haba,habba,habbb,hbaa,hbaba,hbabb,hbba,hbbba,hbbbb⟩

end ChaosF.Proofs

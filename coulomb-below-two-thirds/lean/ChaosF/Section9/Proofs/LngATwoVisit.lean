module

public import ChaosF.Section9.Proofs.LngATwoTrivial
public import ChaosF.Section9.Proofs.LngATwoPay
public import ChaosF.Section9.Proofs.LngATwoScale
public import ChaosF.Section9.Proofs.LngATwoApprox
public import ChaosF.Section9.Proofs.LngAJoint
public import ChaosF.Section9.Proofs.LngAVelScale

/-! # Two visits in the long interval -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest MeasureTheory Set Classical

theorem lngA_two_visit (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, ∀ P : Pm, P.m₀ = m₀ → P.m = m → P.κ = κ → C₁ ≤ P.C → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z →
        (∀ i, i ∉ D.O → (grp D i).card ≤ m₀) → TwoVisit P D := by
  by_cases hpad : 0 < pad
  swap
  · exact ⟨1,one_pos,0,fun _ _ _ _ _ _ hf => (hpad hf.pad_pos).elim⟩
  let k := ⌈κ⌉₊
  let g := ld_m' (m+k)
  obtain ⟨C,hC,Cs,hCs,N₁,h₁⟩ := lngA_joint T pad Cf cf a ha m₀ (g+1) (κ/2) (by positivity)
  obtain ⟨B,hB,N₂,h₂⟩ := lngA_two_union T pad Cf cf
  obtain ⟨N₃,h₃⟩ := lngA_two_scale κ Cs B hκ hCs hB
  obtain ⟨N₄,h₄⟩ := lngA_one_threshold (Cf := Cf) hpad
  obtain ⟨N₅,h₅⟩ := lngA_vel_scale Cf B κ hB hκ
  refine ⟨max 1 (3*C),zero_lt_one.trans_le (le_max_left _ _),N₁+N₂+N₃+N₄+N₅,?_⟩
  intro P _ hm hk hC' f hf φ hφ N hn hN t₀ ht
  obtain ⟨hsmall,hscale⟩ := h₃ N (by omega) hN
  obtain ⟨_,_,hH1,hHpad,hHg⟩ := h₄ N (by omega) hN
  obtain ⟨_,hlog,_⟩ := h₅ N (by omega) hN
  have h₀ : 0 ≤ sc xT N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 := zero_lt_one.trans_le hNr
  let K := (N : ℝ) ^ (κ / 20)
  have hK : 1 ≤ K := Real.one_le_rpow hNr (by positivity)
  have hPK : P.Lv N = K := by unfold Pm.Lv K; rw [hk]
  let Γ := lngA_two_grid φ t₀ N g
  obtain ⟨G,hG,hcount⟩ := h₁ f hf φ hφ N (by omega) hN (by linarith only [h₀,hHpad])
    t₀ ht _ Γ (lngA_two_card φ t₀ N g hN) (lngA_two_set φ t₀ (K+1))
  refine ⟨G,hG,?_⟩
  intro Z hZ D hDφ hDt hDz hsize L₁ L₂ D' hD' hL
  have hLok := fun τ hτ => (hL τ hτ).1
  rw [hm,vc_rpow_neg] at hD'
  have hd : 0 < D' := lt_of_lt_of_le (by positivity) hD'
  by_cases hgood : (L₁.card : ℝ) ≤ N ∧ (L₂.card : ℝ) ≤ N ∧ D' ≤ 1
  swap
  · exact lngA_two_trivial hN ((le_max_left _ _).trans hC') D hH1 L₁ L₂ D' hd hLok hgood
  have hL' : ∀ τ ∈ L₁ ∪ L₂, lngA_GridOk φ t₀ (sc xT N) N m τ ∧ τ.B / τ.U ≤ D' / 8 := by
    intro τ hτ
    obtain ⟨htest,hr⟩ := hL τ hτ
    rw [hk] at hr
    refine ⟨?_,hr.trans ?_⟩
    · rw [← hDφ,← hDt,← hm]
      exact ⟨htest.path,htest.slab,htest.mesh,htest.poly⟩
    · linarith only [mul_le_mul_of_nonneg_right hsmall hd.le]
  let d := ld_D0 (vc_eps N g) D'
  obtain ⟨A,E,ha',he',hA,hE,hd₀,htest,hmean,hcover⟩ := lngA_two_approx hf hφ ht hN
    (zero_lt_one.trans_le hK) k hH1 hHpad hHg h₀ hD' L₁ L₂ hL'
  let s := A.disjSum (E.disjSum {d})
  have hs : s ⊆ Γ := Finset.disjSum_mono hA (Finset.disjSum_mono hE
    (Finset.singleton_subset_iff.mpr (lngA_sep_mem hN g hd.le hgood.2.2)))
  let S := lngA_two_set φ t₀ (K+1) s
  let p := (RepulsiveChaos.markLaw f t₀ S).toReal
  have hp : p ≤ B * (K+1)^2 * ∑ σ ∈ A, ∑ σ' ∈ E, σ.meanSharp d σ' := by
    unfold p S s
    rw [lngA_two_set_eq]
    exact h₂ f hf φ hφ N (by omega) hN t₀ ht (K+1) (by linarith only [hK])
      (g+2) d hd₀ A E htest
  have hlabel (i : Fin N) (hh : ∃ τ ∈ L₁, ∃ τ' ∈ L₂, ∃ u u', D' ≤ |u - u'| ∧
      Hits P D τ u i ∧ Hits P D τ' u' i) : Z i ∈ S := by
    unfold Hits at hh
    rw [hDφ,hDt,hPK,hDz] at hh
    unfold S s
    rw [lngA_two_set_eq]
    exact hcover (Z i) (Z i) hh
  have hpos := lngA_two_nonneg hN D L₁ L₂ D' hd hLok
  have hpos' := lngA_two_grid_nonneg hN hd₀ htest
  have hr : 0 ≤ sc xrho N := Real.rpow_nonneg hN0.le _
  have hr' : sc xrho N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNr
    (by norm_num [xrho,xT,xD,xs,eta])
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hq := hscale _ _ p 1 (N * p) _ _ hpos hpos' zero_le_one le_rfl
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hgood.1 hgood.2.1 hmean hp
    (by rw [mul_one]; exact le_mul_of_one_le_left (by positivity) hCs)
  rw [one_mul] at hq
  have hq' := hscale _ _ p (sc xrho N) _ _ _ hpos hpos' hr hr'
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hgood.1 hgood.2.1 hmean hp le_rfl
  have hc := hcount Z hZ D hDφ hDt hDz hsize s hs
  have hpc := (le_max_right _ _).trans hC'
  constructor
  · refine lngA_two_pay hk hC hpc hlog ha' he' hpos ?_ hc.1 hq
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    simp only [live,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact ⟨hi.1,hlabel i hi.2⟩
  · refine lngA_two_pay hk hC hpc hlog ha' he' (mul_nonneg hr hpos) ?_ hc.2 hq'
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    simp only [live,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact ⟨hi.1,hi.2.1,hlabel i hi.2.2⟩

end ChaosF.Proofs

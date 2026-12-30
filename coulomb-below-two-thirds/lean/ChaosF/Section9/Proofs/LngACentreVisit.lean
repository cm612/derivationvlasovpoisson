module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngACentreUnion
public import ChaosF.Section9.Proofs.LngACentreGrid

public import ChaosF.Section9.Proofs.LngASourceBound
public import ChaosF.Section9.Proofs.LngASourceScale
public import ChaosF.Section9.Proofs.LngASourceCount
public import ChaosF.Section9.Proofs.LngAVelScale

/-! # Counting visits near prescribed centres on disjoint pairs -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest MeasureTheory Set Classical
open scoped ENNReal

theorem lngA_centre_visit (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, ∀ P : Pm, P.m₀ = m₀ → P.m = m → P.κ = κ → C₁ ≤ P.C → ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z →
        (∀ i, i ∉ D.O → (grp D i).card ≤ m₀) → CentreVisit P D := by
  by_cases hpos : 0 < pad ∧ 0 < Cf ∧ 0 < cf
  swap
  · refine ⟨1, one_pos, 0, ?_⟩
    intro P _ _ _ _ f hf
    exact (hpos ⟨hf.pad_pos, hf.C_pos, hf.c_pos⟩).elim
  obtain ⟨hpad, hCf, hcf⟩ := hpos
  obtain ⟨NH, hNH⟩ := lngA_one_threshold (Cf := Cf) hpad
  obtain ⟨B,hB,NB,hB'⟩ := lngA_source_ready T pad Cf cf
  obtain ⟨C,hC,N₁,h₁⟩ := lngA_source_count a (κ/4) ha (by positivity) (m+1)
  obtain ⟨N₂,h₂⟩ := lngA_source_scale κ (4096 * Cf * sp_C0^2) B hκ
  obtain ⟨N₃,h₃⟩ := lngA_vel_scale Cf B κ hB hκ
  refine ⟨4*C,by positivity,NH+NB+N₁+N₂+N₃,?_⟩
  intro P _ hm hk hPC f hf φ hφ N hn hN t₀ ht
  obtain ⟨hH4,hHsmall,hH1,hHpad,hHg⟩ := hNH N (by omega) hN
  obtain ⟨hsmall,hscale⟩ := h₂ N (by omega) hN
  obtain ⟨_,hlog,_⟩ := h₃ N (by omega) hN
  let K := (N : ℝ)^(κ/20)
  have hK : 1 ≤ K := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by positivity)
  have hPK : P.Lv N = K := by unfold Pm.Lv K; rw [hk]
  let H := sc xT N
  let Δ := lngA_centre_grid N m
  let Γ := lngA_source_grid Δ φ t₀ N m
  let A (s : Finset (Phase ⊕ VisitTest ⊕ ℝ ⊕ ℝ ⊕ ℝ)) :=
    {z | ∃ c ∈ s.toLeft, ∃ V ∈ s.toRight.toRight.toRight.toRight,
      ‖Sparse.mark H 0 0 z - c‖ ≤ (K+1)*V}
  let R := lngA_srel (α := Phase) φ t₀ H (K+1)
  let ν := RepulsiveChaos.markLaw f t₀
  obtain ⟨hν,hprod⟩ := dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hpad ht)
  have hΔ := lngA_centre_card N m hN
  obtain ⟨G,hG,hcount⟩ := h₁ N (by omega) hN ν hν _ Γ
    (lngA_source_card Δ φ t₀ N m hN hΔ) A R
  refine ⟨G,by rw [hprod N]; exact hG,?_⟩
  intro Z hZ D hDφ hDt hDz _ Cen L₂ y d V hCen hL hpoly hyd hd hV F hF hw
  have hsm : (P.Lv N+1)*(N : ℝ)^(-P.κ) ≤ 1/16 := by rw [hPK,hk]; exact hsmall
  obtain ⟨hq,σ,hσ,r,hr,e,he,hcard,hsub,hmeas,hcost⟩ := hB' f hf φ hφ N (by omega) hN t₀ ht
    hH1 hHpad hHg P D hDφ hDt (hPK.symm ▸ hK) hsm L₂ y d (hpoly y (by simp))
    (hpoly d (by simp)) hyd hd hL
  rw [hm] at hσ hr he
  rw [hPK] at hsub hmeas hcost
  have hV' := hpoly V (by simp)
  rw [hm] at hV' hCen
  obtain ⟨Λ,hΛ,hΛc,U,hU,hVU,hUV,hhit⟩ := lngA_centre_round hN hK (V := V) ⟨hV',hV⟩ Cen hCen
  let s := lngA_scode Λ σ r e U
  have hs : s ⊆ Γ := lngA_scode_sub hΛ hσ hr he hU
  have heq : R s = lngA_source_rel φ t₀ H (K+1) r (e/2) σ := lngA_srel_eq _ _ _ _ _ _ _ _ _
  have hrel (j) (hj : j ∈ F) : Z j.2 ∈ A s ∧ (Z j.2,Z j.1) ∈ R s := by
    obtain ⟨⟨c,hc,hwc⟩,hj'⟩ := hw j hj
    obtain ⟨w,hw',hw''⟩ := hhit c hc
    rw [hPK,hDz] at hwc
    refine ⟨?_,?_⟩
    · simp only [A,s,lngA_scode,Finset.toLeft_disjSum,Finset.toRight_disjSum,Set.mem_ofPred_eq]
      exact ⟨w,hw',U,Finset.mem_singleton_self _,hw'' _ hwc⟩
    rw [heq]
    apply hsub
    unfold Hits Block.bar at hj'
    rw [hPK,hDz] at hj'
    exact hj'
  let q := H * y^2 * (∑ τ ∈ L₂, cost τ) / d^3
  have hc := hcount Z hZ s hs (by rwa [heq]) (B*K^4*q)
    (mul_nonneg (by positivity) hq) (by rw [heq]; exact hcost) D F hF hrel
  have hH : 0 < H := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hv0 := (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans hV'
  have hu0 := hv0.trans hVU
  have hmL : 0 ≤ (Cen.card : ℝ) * (H^3 * V^6) := by positivity
  let p := (ν (A s)).toReal
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  have hmass : p ≤ (4096 * Cf * sp_C0^2)*K^6*(Cen.card * (H^3 * V^6)) := by
    simp only [p,A,s,lngA_scode,Finset.toLeft_disjSum,Finset.toRight_disjSum,
      Finset.mem_singleton,exists_eq_left]
    exact lngA_centre_union hf hφ ht hH hK hu0 hUV Cen Λ hΛc
  have hmain := hscale p (B*K^4*q) _ q hp (mul_nonneg (by positivity) hq) hmL hq hmass le_rfl
  have he' : (N : ℝ) * H * y^2 * (∑ τ ∈ L₂, cost τ) / d^3 = (N : ℝ)*q := by unfold q; ring
  unfold H at he'
  have hc' : (Cen.card : ℝ) * (N * sc xT N ^ 3 * V ^ 6) =
      (N : ℝ) * (Cen.card * (H^3 * V^6)) := by unfold H; ring
  rw [he',hc']
  exact lngA_source_pay hk hC hPC hlog hΛc hcard
    (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hq)) hc hmain

end ChaosF.Proofs

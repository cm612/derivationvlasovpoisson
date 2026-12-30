module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngASourceBound
public import ChaosF.Section9.Proofs.LngASourceScale
public import ChaosF.Section9.Proofs.LngASourceCount
public import ChaosF.Section9.Proofs.LngAVelScale

/-! # Counting source encounters on disjoint pairs -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest MeasureTheory Set Classical
open scoped ENNReal

theorem lngA_source_visit (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, ∀ P : Pm, P.m₀ = m₀ → P.m = m → P.κ = κ → C₁ ≤ P.C → ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z →
        (∀ i, i ∉ D.O → (grp D i).card ≤ m₀) → SourceVisit P D := by
  by_cases hpos : 0 < pad ∧ 0 < Cf ∧ 0 < cf
  swap
  · refine ⟨1, one_pos, 0, ?_⟩
    intro P _ _ _ _ f hf
    exact (hpos ⟨hf.pad_pos, hf.C_pos, hf.c_pos⟩).elim
  obtain ⟨hpad, hCf, hcf⟩ := hpos
  obtain ⟨M, hM0, hM⟩ := vp_vel_lint cf hcf
  let Cv := lngA_visit_coeff Cf M
  have hCv : 0 < Cv := (lngA_visit_constant hCf.le hM0).1
  obtain ⟨NH, hNH⟩ := lngA_one_threshold (Cf := Cf) hpad
  obtain ⟨B,hB,NB,hB'⟩ := lngA_source_ready T pad Cf cf
  obtain ⟨C,hC,N₁,h₁⟩ := lngA_source_count a (κ/4) ha (by positivity) (m+1)
  obtain ⟨N₂,h₂⟩ := lngA_source_scale κ (128*Cv) B hκ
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
  let Δ := lngA_long_grid φ t₀ H N m
  let Γ := lngA_source_grid Δ φ t₀ N m
  let A (s : Finset (VisitTest ⊕ VisitTest ⊕ ℝ ⊕ ℝ ⊕ ℝ)) :=
    {z | ∃ τ ∈ s.toLeft, ∃ u, τ.Hit φ t₀ (K+1) u z}
  let R := lngA_srel (α := VisitTest) φ t₀ H (K+1)
  let ν := RepulsiveChaos.markLaw f t₀
  obtain ⟨hν,hprod⟩ := dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hpad ht)
  have hΔ : Δ.card ≤ (2*N)^(40*m+62) :=
    (Nat.le_succ _).trans (lngA_long_grid_card φ t₀ H N m hN)
  obtain ⟨G,hG,hcount⟩ := h₁ N (by omega) hN ν hν _ Γ
    (lngA_source_card Δ φ t₀ N m hN hΔ) A R
  refine ⟨G,by rw [hprod N]; exact hG,?_⟩
  intro Z hZ D hDφ hDt hDz _ L₁ L₂ y d hL hpoly hyd hmesh hd F hF hw
  have hsm : (P.Lv N+1)*(N : ℝ)^(-P.κ) ≤ 1/16 := by rw [hPK,hk]; exact hsmall
  obtain ⟨hq,σ,hσ,r,hr,e,he,hcard,hsub,hmeas,hcost⟩ := hB' f hf φ hφ N (by omega) hN t₀ ht
    hH1 hHpad hHg P D hDφ hDt (hPK.symm ▸ hK) hsm L₂ y d (hpoly y (by simp))
    (hpoly d (by simp)) hyd hd (fun τ hτ => ⟨hL τ (Finset.mem_union_right _ hτ),hmesh τ hτ⟩)
  rw [hm] at hσ hr he
  rw [hPK] at hsub hmeas hcost
  obtain ⟨Λ,hΛ,hΛc,hmean,hhit⟩ := lngA_long_grid_mean hf hN P D (by rwa [hDφ])
    (by rwa [hDt]) hH1 hHpad hHg L₁ (fun τ hτ => hL τ (Finset.mem_union_left _ hτ))
  rw [hDφ,hDt,hm] at hΛ
  let s := lngA_scode Λ σ r e r
  have hs : s ⊆ Γ := lngA_scode_sub hΛ hσ hr he hr
  have heq : R s = lngA_source_rel φ t₀ H (K+1) r (e/2) σ := lngA_srel_eq _ _ _ _ _ _ _ _ _
  have hrel (j) (hj : j ∈ F) : Z j.2 ∈ A s ∧ (Z j.2,Z j.1) ∈ R s := by
    obtain ⟨⟨τ,hτ,u,hu⟩,hj'⟩ := hw j hj
    obtain ⟨γ,hγ,hγ'⟩ := hhit τ hτ
    have hz := hγ' u (D.γ 0 j.2) hu
    rw [hDφ,hDt,hPK,hDz] at hz
    refine ⟨⟨γ,by simpa only [s,lngA_scode,Finset.toLeft_disjSum] using hγ,u,hz⟩,?_⟩
    rw [heq]
    apply hsub
    unfold Hits Block.bar at hj'
    rw [hPK,hDz] at hj'
    exact hj'
  let q := H * y^2 * (∑ τ ∈ L₂, cost τ) / d^3
  have hc := hcount Z hZ s hs (by rwa [heq]) (B*K^4*q)
    (mul_nonneg (by positivity) hq) (by rw [heq]; exact hcost) D F hF hrel
  have hmΛ : 0 ≤ ∑ τ ∈ Λ, τ.mean := by
    refine Finset.sum_nonneg fun τ hτ => ?_
    obtain ⟨hl,hu,_⟩ := lngA_grid_ok_facts hN (lngA_long_grid_mem_ok (hΛ hτ))
    exact vp_mean_nonneg τ hl hu.le
  have hmL : 0 ≤ ∑ τ ∈ L₁, τ.mean := by linarith only [hmΛ,hmean]
  let p := (ν (A s)).toReal
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  have hmass : p ≤ 128 * Cv * K^6 * ∑ τ ∈ L₁, τ.mean := by
    have h : ν (A s) ≤ ENNReal.ofReal (Cv * K^4 * (128 * ∑ τ ∈ L₁, τ.mean)) := by
      simp only [A,s,lngA_scode,Finset.toLeft_disjSum]
      exact (lngA_visit_grid_mass hf hφ ht hH4 hHsmall hK hM0 hM hN Λ hΛ).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmean (by positivity)))
    have hp' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity)] at hp'
    refine hp'.trans ?_
    rw [show Cv * K^4 * (128 * ∑ τ ∈ L₁, τ.mean) =
      128 * Cv * K^4 * (∑ τ ∈ L₁, τ.mean) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hK (by decide : 4 ≤ 6)) (by positivity)) hmL
  have hmain := hscale p (B*K^4*q) _ q hp (mul_nonneg (by positivity) hq) hmL hq hmass le_rfl
  have he' : (N : ℝ) * H * y^2 * (∑ τ ∈ L₂, cost τ) / d^3 = (N : ℝ)*q := by unfold q; ring
  unfold H at he'
  rw [he']
  exact lngA_source_pay hk hC hPC hlog hΛc hcard
    (mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hq)) hc hmain

end ChaosF.Proofs

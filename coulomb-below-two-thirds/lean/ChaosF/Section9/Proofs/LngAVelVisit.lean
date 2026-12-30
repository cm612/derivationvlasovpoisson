module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngASingle
public import ChaosF.Section9.Proofs.LngAVelGrid
public import ChaosF.Section9.Proofs.LngAVelScale
public import ChaosF.Section9.Proofs.LngAVelApprox

/-! # Visits with a prescribed launch velocity (L10220–10234) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest MeasureTheory Set Classical
open scoped ENNReal

theorem lngA_vel_visit (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, ∀ P : Pm, P.m₀ = m₀ → P.m = m → P.κ = κ → C₁ ≤ P.C → ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z →
        (∀ i, i ∉ D.O → (grp D i).card ≤ m₀) → VelVisit P D := by
  by_cases hpad : 0 < pad
  swap
  · exact ⟨1,one_pos,0,fun _ _ _ _ _ _ hf => (hpad hf.pad_pos).elim⟩
  obtain ⟨B,hB,hprob⟩ := lngA_vel_mass T pad Cf cf
  obtain ⟨N₁,h₁⟩ := lngA_one_threshold (Cf := Cf) hpad
  obtain ⟨N₂,h₂⟩ := lngA_vel_scale Cf B κ hB hκ
  obtain ⟨C,hC,N₃,h₃⟩ := lngA_single_catalogue a (κ/2) ha (by linarith) (m+1)
  refine ⟨2*C, by positivity, N₁+N₂+N₃, ?_⟩
  intro P _ hPm hPk hPC f hf φ hφ N hn hN t₀ ht
  obtain ⟨hH4,hHsmall,hH1,hHpad,hHg⟩ := h₁ N (by omega) hN
  obtain ⟨hHc,hlog,hscale⟩ := h₂ N (by omega) hN
  let K := (N : ℝ) ^ (κ / 20)
  have hK : 1 ≤ K := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by positivity)
  have hPK : P.Lv N = K := by unfold Pm.Lv K; rw [hPk]
  let Γ := lngA_vel_grid φ t₀ N m
  let ν := RepulsiveChaos.markLaw f t₀
  obtain ⟨hν,hprod⟩ := dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hpad ht)
  obtain ⟨G,hG,hcount⟩ := h₃ N (by omega) hN ν hν _ Γ (lngA_vel_card φ t₀ N m hN)
    (lngA_vel_set φ t₀ (K+1))
  refine ⟨G,by rw [hprod N]; exact hG,?_⟩
  intro Z hZ D hDφ hDt hDz _ Lst Vs V hL hVs hV
  rw [hPm] at hVs hV
  obtain ⟨W,hW,hWc,R,hR,hVR,hRV,hround⟩ := lngA_vel_round hN hK hV Vs hVs
  obtain ⟨σ,hσ,hσc,hcost,hhit⟩ := lngA_vel_approx hf hN P D (by rwa [hDφ])
    (by rwa [hDt]) hH1 hHpad hHg Lst hL
  rw [hDφ, hDt, hPm] at hσ
  let s := σ.disjSum (W.disjSum {R})
  have hsub : s ⊆ Γ := Finset.disjSum_mono hσ
    (Finset.disjSum_mono hW (Finset.singleton_subset_iff.mpr hR))
  let S := lngA_vel_set φ t₀ (K+1) s
  have hlabels : live D.O (fun i => (∃ v ∈ Vs, ‖(D.γ 0 i).2 - v‖ ≤ P.Lv N * V) ∧
      ∃ τ ∈ Lst, ∃ u, Hits P D τ u i) ⊆ Finset.univ.filter (fun i : Fin N => Z i ∈ S) := by
    intro i hi
    simp only [live, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨_,⟨v,hv,hx⟩,τ,hτ,u,hu⟩ := hi
    obtain ⟨γ,hγ,hh⟩ := hhit τ hτ
    have hi' := hh u (D.γ 0 i) hu
    rw [hDφ,hDt,hPK,hDz] at hi'
    rw [hDz,hPK] at hx
    obtain ⟨w,hw,hw'⟩ := hround v hv
    simp only [S,s,lngA_vel_set,Finset.mem_filter,Finset.mem_univ,true_and,mem_setOf_eq,
      Finset.toLeft_disjSum,Finset.toRight_disjSum]
    exact ⟨R,Finset.mem_singleton_self _,w,hw,hw' _ hx,γ,hγ,u,hi'⟩
  have hV0 : 0 ≤ V := (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans hV.1
  have hR0 := hV0.trans hVR
  let E := B * (K + 1) ^ 4 * ((K + 1) * R) ^ 3
  have hE : 0 ≤ E := by unfold E; positivity
  have hc (τ) (hτ : τ ∈ σ) : 0 ≤ cost τ := by
    obtain ⟨hl,hu,_⟩ := lngA_grid_ok_facts hN (lngA_long_grid_mem_ok (hσ hτ))
    unfold cost
    positivity
  have hmσ : 0 ≤ ∑ τ ∈ σ, cost τ := Finset.sum_nonneg hc
  have hm : 0 ≤ ∑ τ ∈ Lst, cost τ := by linarith
  have hmass : ν S ≤ ENNReal.ofReal (W.card * (E * ∑ τ ∈ σ, cost τ)) := by
    refine lngA_vel_union ν φ t₀ (K+1) R E σ W (fun τ hτ => mul_nonneg hE (hc τ hτ)) ?_
    intro v _ τ hτ
    refine (hprob f hf φ hφ t₀ ht _ hH4 hHsmall hHc (K+1) (by linarith) N (m+1) hN τ
      (lngA_long_grid_mem_ok (hσ hτ)) v ((K+1)*R) (by positivity)).trans_eq ?_
    congr 1
    unfold E
    ring
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  let X := (Vs.card : ℝ) * (N * ∑ τ ∈ Lst, cost τ * V ^ 3)
  have hx : 0 ≤ X := by
    unfold X
    rw [← Finset.sum_mul]
    positivity
  have hscaled : (N : ℝ) ^ (κ / 2) * (N * (ν S).toReal) ≤ (N : ℝ) ^ κ * X := by
    have hreal' : (ν S).toReal ≤ Vs.card * (E * (16 * ∑ τ ∈ Lst, cost τ)) :=
      hreal.trans (mul_le_mul (Nat.cast_le.mpr hWc) (mul_le_mul_of_nonneg_left hcost hE)
        (mul_nonneg hE hmσ) (Nat.cast_nonneg _))
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hreal' (Nat.cast_nonneg N))
      (by positivity : 0 ≤ (N : ℝ) ^ (κ / 2))).trans ?_
    have hfactor := mul_le_mul_of_nonneg_right (hscale V R hV0 hR0 hRV)
      (show 0 ≤ (Vs.card : ℝ) * (N * ∑ τ ∈ Lst, cost τ) by positivity)
    unfold X
    rw [← Finset.sum_mul]
    change (N : ℝ) ^ (κ/2) * (E * 16) * _ ≤ _ at hfactor
    linarith only [hfactor]
  have hlen : (s.card : ℝ) ≤ (Lst.card : ℝ) + Vs.card + 1 := by
    unfold s
    rw [Finset.card_disjSum, Finset.card_disjSum, Finset.card_singleton]
    exact_mod_cast (show σ.card + (W.card + 1) ≤ Lst.card + Vs.card + 1 by omega)
  let Y := (Lst.card : ℝ) + Vs.card + likelihoodScale N / logScale N + (N : ℝ) ^ κ * X
  have hpos : 0 ≤ (N : ℝ) ^ κ * X := by positivity
  have hY : 0 ≤ Y := by unfold Y; linarith [Nat.cast_nonneg (α := ℝ) Lst.card, Nat.cast_nonneg (α := ℝ) Vs.card]
  have hle : (s.card : ℝ) + likelihoodScale N / logScale N +
      (N : ℝ) ^ (κ / 2) * (N * (ν S).toReal) ≤ 2 * Y := by
    unfold Y
    linarith [Nat.cast_nonneg (α := ℝ) Lst.card, Nat.cast_nonneg (α := ℝ) Vs.card]
  refine (Nat.cast_le.mpr (Finset.card_le_card hlabels)).trans ((hcount Z hZ s hsub).trans ?_)
  unfold cap
  rw [hPk]
  refine (mul_le_mul_of_nonneg_left hle hC.le).trans ?_
  rw [← mul_assoc, mul_comm C]
  exact mul_le_mul_of_nonneg_right hPC hY

end ChaosF.Proofs

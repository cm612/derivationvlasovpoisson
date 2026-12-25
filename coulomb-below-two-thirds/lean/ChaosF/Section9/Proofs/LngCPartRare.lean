module

public import ChaosF.Section9.Proofs.LngCPartBase
public import ChaosF.Section9.Proofs.LngCPartVisits
public import ChaosF.Section9.Proofs.LngCPartQuota
public import ChaosF.Section9.Proofs.LngCPartVisitNum
public import ChaosF.Section9.Proofs.LngCPushCap

/-! The separated sampled visits occupy a vanishing fraction of the prefix. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc ep)
open S9 Set Classical

theorem lngC_part_rare (P : Pm) (hκ : 0<P.κ) (hP : 0<P.C) (θ : ℝ) (hθ : 0<θ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ D : Block N, lngC_PartBase P D → likelihoodScale N ≤ D.k →
      ∀ {a b M v ρ x ξ z : ℝ}, lngC_PartRow a b M v ρ → x ∈ Icc 0 v →
      lngC_PartSlab a b M x ρ ξ z → ∀ I : Finset (Fin N), I ⊆ D.Oᶜ →
      ∀ sec : Bool, (if sec then xrho else 0) = ρ → (sec = true → ∀ i ∈ I, Sec D i) →
      ∀ K : ℕ, (K:ℝ) ≤ 3*sc ξ N →
      ∀ (X : ℕ → Finset (Fin N)) (F : Fin N → ℕ → Finset (Fin N))
        (t : Fin N → ℕ → Fin N → ℝ) (τ : ℕ → Fin N → VisitTest),
      let δ := sc (xT-z) N
      let l := sc (xT-ξ) N
      let B := sc (xT-a+4*lngC_part_δ) N
      let U := sc (-x+4*lngC_part_δ) N
      (∀ i ∈ I, ∀ p ∈ Finset.range K, F i p ⊆ X p) →
      (∀ p ∈ Finset.range K, ((X p).card : ℝ) ≤ P.C*likelihoodScale N) →
      (∀ i ∈ I, ∀ u : ℝ, sc (M-x-110*lngC_part_δ) N ≤
        ((∑ p ∈ Finset.range K, ((F i p).filter fun j => δ ≤ |u-t i p j|).card : ℕ):ℝ)) →
      (∀ p ∈ Finset.range K, ∀ j ∈ X p,
        (τ p j).start = (p:ℝ)*l ∧ (τ p j).len = l ∧ (τ p j).B = B ∧ (τ p j).U = U ∧
        LOk P D (τ p j) ∧ B/U ≤ (N:ℝ)^(-P.κ)*δ) →
      (∀ i ∈ I, ∀ p ∈ Finset.range K, ∀ j ∈ F i p, Hits P D (τ p j) (t i p j) i) →
      (I.card:ℝ) ≤ θ*D.k := by
  obtain ⟨N₁, hquota⟩ := lngC_part_quota P hP
  obtain ⟨N₂, hcap⟩ := lngC_push_cap P hκ hP θ hθ
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN₀ D hbase hk a b M v ρ x ξ z hr hx hs I hI sec hρ hsec K hK X F t τ δ l B U hF hΩ hh hτ hhit
  have hN := hbase.n
  obtain ⟨k, Ω, m, hΩ', hpos, hm, hR, hlarge⟩ :=
    hquota N ((le_max_left _ _).trans hN₀) hN M x hr.power.1 hx.1
  have hIcard : I.card < 2^m :=
    (I.card_le_univ.trans_eq (Fintype.card_fin N)).trans_lt hm
  have hδp : (N:ℝ)^(-(P.m:ℝ)) ≤ δ := by
    have hz := hs.2.2.2.2.2.2.2.1
    have hz' : z + x + eta ≤ a := hz.trans (min_le_left _ _)
    have ha := hr.range.2.1
    have hm' : (4:ℝ) ≤ P.m := by exact_mod_cast hbase.m
    have hη : 0 < eta := by norm_num [eta]
    have hexp : -(P.m:ℝ) ≤ xT-z := by
      norm_num [xT, eta] at ha ⊢
      linarith [hx.1]
    exact dps_sc_mono (by omega) hexp
  have hsamp := lngC_part_visits P D hP hbase.visits I hI sec hsec δ l B U K k Ω m X F t τ
    (dps_sc_pos hN _) hδp (dps_sc_pos hN _) (dps_sc_pos hN _).le
    hF (fun p hp => by exact_mod_cast (hΩ p hp).trans hΩ')
    hpos hIcard (fun i hi u => hlarge _ (hh i hi u)) hτ hhit
  have hscale : (if sec then sc xrho N else 1) = sc ρ N := by
    rw [← hρ]
    cases sec <;> simp [sc]
  rw [hscale] at hsamp
  obtain ⟨hL, hmean⟩ := lngC_part_visit_num hN hbase.eight hr hx hs K (2*m*k) hK hR
  have hsmall : sc (ep-100*lngC_part_δ) N ≤ (N:ℝ)^(-(2*P.κ))*D.k := by
    calc
      _ ≤ sc (ep+(-(2*P.κ))) N := dps_sc_mono (by omega) (by linarith [hbase.κ.2, lngC_part_δ_pos])
      _ = (N:ℝ)^(-(2*P.κ))*likelihoodScale N := by
        rw [add_comm ep, ← lngC_part_mul hN]
        rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact hsamp.trans (hcap N ((le_max_right _ _).trans hN₀) hN _ _ _ hk
    (hL.trans hsmall) (hmean.trans hsmall))

end ChaosF.Proofs

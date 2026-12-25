module

public import ChaosF.Section9.Proofs.LngCPartRare
public import ChaosF.Section9.Proofs.LngAPartTest
public import ChaosF.Section9.Proofs.LngAPartMany
public import ChaosF.Section9.Proofs.LngCSlabs

/-! Construct the partner visit lists on the short slabs. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9 Set Classical

theorem lngC_part_slabs (P : Pm) (hκ : 0<P.κ) (hP : 0<P.C) (θ : ℝ) (hθ : 0<θ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ D : Block N, lngC_PartBase P D → likelihoodScale N ≤ D.k →
      ∀ {a b M v ρ x ξ z : ℝ}, lngC_PartRow a b M v ρ → x ∈ Icc 0 v →
      lngC_PartSlab a b M x ρ ξ z → ξ ∈ P.𝒵 →
      ∀ I : Finset (Fin N), I ⊆ D.Oᶜ → ∀ sec : Bool, (if sec then xrho else 0) = ρ →
        (sec = true → ∀ i∈I, Sec D i) →
        (∀ i∈I, sc (M-x-100*lngC_part_δ) N ≤ ((lngC_part_set D a b x i).card:ℝ)) →
        (I.card:ℝ) ≤ θ*D.k := by
  obtain ⟨N₀, hrare⟩ := lngC_part_rare P hκ hP θ hθ
  refine ⟨N₀, ?_⟩
  intro N hN₀ D hbase hk a b M v ρ x ξ z hr hx hs hξ I hI sec hρ hsec hcard
  let l := sc (xT-ξ) N
  let K := lngC_slabCount D.tf l
  have hl : 0 < l := dps_sc_pos hbase.n _
  have hs₀ (p : ℕ) (hp : p ∈ Finset.range K) : (p:ℝ)*l ∈ Icc 0 D.tf :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hl.le, lngC_slab_start_le hl hbase.range.1 ⟨p, Finset.mem_range.mp hp⟩⟩
  have her (p : ℕ) : ∃ Er : Finset (Fin N), p ∈ Finset.range K →
      (Er.card : ℝ) ≤ P.C * likelihoodScale N ∧
      TubeCounts P D.φ (D.t₀ + p*l) (D.γ (p*l)) Er (fun _ => True) 1 := by
    by_cases hp : p ∈ Finset.range K
    · obtain ⟨Er, hEr⟩ := hbase.slabs ξ hξ p (hs₀ p hp).2
      exact ⟨Er, fun _ => hEr⟩
    · exact ⟨∅, fun h => (hp h).elim⟩
  choose Er hEr using her
  let X (p : ℕ) := (Er p).filter (fun j => lngC_PartTrack D j (p*l) b)
  let E (i : Fin N) (p : ℕ) := lngC_part_hits D a b x i (p*l) l
  let F (i : Fin N) (p : ℕ) := E i p ∩ X p
  have htimes (i : Fin N) (p : ℕ) (j : Fin N) : ∃ u : ℝ, j ∈ E i p →
      u ∈ Icc (p*l) (p*l+l) ∧ lngC_PartTouch D a b x i j u := by
    by_cases hj : j ∈ E i p
    · simp only [E, lngC_part_hits, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨_, u, hu, ht⟩ := hj
      exact ⟨u, fun _ => ⟨hu, ht⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose t ht using htimes
  have htests (p : ℕ) (j : Fin N) : ∃ τ : VisitTest, p ∈ Finset.range K → j ∈ X p →
      (τ.start = p*l ∧ τ.len = l ∧ τ.B = sc (xT-a+4*lngC_part_δ) N ∧
        τ.U = sc (-x+4*lngC_part_δ) N ∧ LOk P D τ ∧ sc (xT-a+4*lngC_part_δ) N / sc (-x+4*lngC_part_δ) N ≤ (N:ℝ)^(-P.κ)*sc (xT-z) N) ∧
      ∀ i u, u ∈ Icc (p*l) (p*l+l) → lngC_PartTouch D a b x i j u → Hits P D τ u i := by
    by_cases h : p ∈ Finset.range K ∧ j ∈ X p
    · have htrack : lngC_PartTrack D j (p*l) b := (Finset.mem_filter.mp h.2).2
      obtain ⟨τ, hτ, hhit⟩ := lngA_part_test hbase.n hbase.eight P hbase.m hbase.κ D hbase.flow
        hr hx hs hbase.range.2 j (p*l) (hs₀ p h.1) htrack
      exact ⟨τ, fun _ _ => ⟨hτ, hhit⟩⟩
    · exact ⟨⟨fun _ => 0, 0, 0, 0, 0⟩, fun hp hj => (h ⟨hp, hj⟩).elim⟩
  choose τ hτ using htests
  have hK : (K:ℝ) ≤ 3*sc ξ N := by
    have hl' : l ≤ sc xT N :=
      dps_sc_mono (by have := hbase.n; omega) (by linarith [hs.1, show 0 < eta by norm_num [eta]])
    have h := (lngC_slab_bounds hl hl' hbase.range.1 hbase.range.2).2
    change (K:ℝ) ≤ 3 * sc xT N / sc (xT-ξ) N at h
    rw [mul_div_assoc, lngC_part_div hbase.n, sub_sub_cancel] at h
    exact h
  apply hrare N hN₀ D hbase hk hr hx hs I hI sec hρ hsec K hK X F t τ
  · intro i _ p _
    exact Finset.inter_subset_right
  · intro p hp
    exact (show ((X p).card:ℝ) ≤ (Er p).card by exact_mod_cast Finset.card_filter_le _ _).trans (hEr p hp).1
  · intro i hi u
    exact lngA_part_many hbase hr hx hs i (hcard i hi) Er (t i)
      (fun p hp => (hEr p hp).2) (fun p _ j hj => ht i p j hj) u
  · intro p hp j hj
    exact (hτ p j hp hj).1
  · intro i _ p hp j hj
    obtain ⟨he, hx'⟩ := Finset.mem_inter.mp hj
    exact (hτ p j hp hx').2 i _ (ht i p j he).1 (ht i p j he).2

end ChaosF.Proofs

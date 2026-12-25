module

public import ChaosF.Section9.Proofs.LngCTargetCollect

/-! # A pair of sampled lists at a prescribed level -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest sc)
open S9 Set Classical

def lngC_LevelPick {N : ℕ} (D : Block N) (H : Entries N) (P : Pm)
    (t D' R : ℝ) (S : Finset ℝ) : Prop :=
  ∀ x ∈ Icc xe xf, ∀ g : ℝ, ∀ drop : Prop,
    (g = 1 ∧ (drop → x = xe)) ∨ (g = sc xrho N ∧ x = xf) →
    ∀ s : Fin N → ℝ, (∀ i, 0 ≤ s i) →
    ∃ A B : Finset VisitTest, FinalList P D D' x A ∧
      (∀ τ ∈ A, τ.B / τ.U ≤ sc (-2*P.κ) N * sc (xT+x-xD) N) ∧
      lngC_Rare P D (D.k * (sc xD N / D')) g B ∧
      ∀ U ∈ S, ∀ i, lngC_Portion D H t R (D' / sc (P.κ/1000) N) U x (s i) i →
        (∃ τ ∈ B, ∃ u, Hits P D τ u i) ∨
        (¬ drop ∧ ∃ τ ∈ A, ∃ u, s i ≤ u ∧ Hits P D τ u i)

theorem lngC_target_level :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ (D : Block N) (H : Entries N)
      (P Q : Pm) (m : ℕ) (t D' R : ℝ) (S : Finset ℝ),
      BetaRange D.β → likelihoodScale N ≤ D.k → 0 < D' → D' ≤ sc xD N →
      0 < P.κ ∧ P.κ ≤ 1 / 1000000000 → m ≤ P.m → 7 ≤ P.m →
      Q.Lv N = sc (P.κ / 1000) N → Q.Lv N + max R 1 ≤ sc (P.κ / 400) N →
      (C+1) * (logScale N+1) ≤ sc (P.κ / 1000) N →
      logScale N ^ 4 ≤ sc (1 / 100000) N → (S.card : ℝ) ≤ sc (P.κ/100) N →
      sc xT N ≤ sc xr N / 4 →
      (∀ U ∈ S, sc xr N / 4 ≤ U ∧ U ≤ (N : ℝ) ^ (5 : ℝ) ∧
        ∀ z ∈ Icc (1 / 100 : ℝ) (261 / 1000 + xD), lngC_Tubes Q m D H t z U) →
      (∀ i, ∀ u ∈ Icc 0 t, u ≤ entry D H i → ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ sc xr N / 4) →
      lngC_LevelPick D H P t D' R S := by
  obtain ⟨C,hC,hone⟩ := lngC_target_one
  obtain ⟨N₀,hslab⟩ := lngC_target_slab
  refine ⟨C,hC,N₀,?_⟩
  intro N hn hN D H P Q m t D' R S hβ hk hd hd' hκ hm hm' hQ hbig hlog hl hs hxr ht hv
  intro x hx g drop hg s hstart
  have hchoose (U : ℝ) (hu : U ∈ S) : ∃ z : ℝ, ∃ L : Finset VisitTest,
      (sc xT N ≤ U ∧ z ≤ lngC_M ∧ min 1 U = sc (z - lngC_M) N ∧
        lngC_slabLen N z U * U = sc (xT - lngC_M) N ∧ lngC_Catalogue P D D' z U x L) ∧
      ∀ i, lngC_Portion D H t R (D' / sc (P.κ/1000) N) U x (s i) i →
        ∃ τ ∈ L, ∃ u ∈ Icc (s i) t, Hits P D τ u i := by
    obtain ⟨hU,hU',htub⟩ := ht U hu
    obtain ⟨z,hz,he,hle,hscale,hlen⟩ := hslab N hn hN U hU
    obtain ⟨L,hL,hcov⟩ := hone N hN D H P Q m t z U x D' R s hβ hk hd hd' hκ hm hm'
      hQ hbig hlog hx (by linarith [hz.1]) (hxr.trans hU) hU' hscale hlen (htub z hz)
      hstart (fun i u h he => (hv i u h he).trans hU)
    exact ⟨z,L,⟨hxr.trans hU,hle,he,hlen,hL⟩,hcov⟩
  choose! z L hL hcov using hchoose
  have hk' : 0 ≤ D.k := (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans hk
  obtain ⟨A,B,hA,hsep,hB,hh⟩ := lngC_target_collect hN hκ hβ hk' hd hl hs drop hg z L hL
  refine ⟨A,B,hA,hsep,hB,?_⟩
  intro U hu i hi
  obtain ⟨τ,hτ,u,hu',hhit⟩ := hcov U hu i hi
  rcases hh U hu τ hτ with he | ⟨hdp,ha⟩
  · exact Or.inl ⟨τ,he,u,hhit⟩
  exact Or.inr ⟨hdp,τ,ha,u,hu'.1,hhit⟩

end ChaosF.Proofs

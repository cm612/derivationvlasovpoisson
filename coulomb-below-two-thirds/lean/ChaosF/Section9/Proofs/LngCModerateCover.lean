module

public import ChaosF.Section9.Proofs.LngCModerateMatch
public import ChaosF.Section9.Proofs.LngCModerateRecord

/-! Cover every qualifying moderate contact at a fixed level by a small set of labels. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9 Set Classical

/-- The group closure of a maximal moderate matching covers all qualifying contacts. -/
theorem lngC_mod_cover {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N) (hm : 2 ≤ P.m)
    (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000) (hC : 0 < P.C) (hl : logScale N ≤ (N : ℝ) ^ P.κ)
    (hβ : BetaRange D.β) (hp : PartnerVisit P D) (hO : Closed D D.O)
    (hsize : ∀ i, i ∉ D.O → (grp D i).card ≤ P.m₀) (D' : ℝ)
    (hk : likelihoodScale N ≤ D.k * (sc xD N / D')) (x : ℝ) (hx : x ∈ Icc xe xD)
    (L : Finset VisitTest) (hL : FinalList P D D' x L) :
    ∃ W : Finset (Fin N), (W.card : ℝ) ≤ 12 * P.m₀ * P.C * (D.k * (sc xD N / D') / logScale N) ∧
      ∀ i j, i ∉ D.O → j ∉ D.O → i ≠ j → lngC_mod_contact P D x L i j → i ∈ W ∨ j ∈ W := by
  let E := Finset.univ.filter fun e : Fin N × Fin N =>
    (e.1 ∉ D.O ∧ e.2 ∉ D.O ∧ e.1 ≠ e.2) ∧ lngC_mod_contact P D x L e.1 e.2
  have hE (e : Fin N × Fin N) : e ∈ E ↔
      (e.1 ∉ D.O ∧ e.2 ∉ D.O ∧ e.1 ≠ e.2) ∧ lngC_mod_contact P D x L e.1 e.2 := by
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨M, hME, hM, W, _, _, hW, hcover⟩ :=
    lngC_push_match P D hO hsize E (fun e he => ((hE e).1 he).1)
  have hMcard := lngC_mod_match hN P D hm hκ hC hl hβ hp D' hk x hx L hL M hM (by
    intro e he
    obtain ⟨hsec, τ, hτ, u₂, hu₂, u₁, hu₁, _, hvel, hpos⟩ := ((hE e).1 (hME he)).2
    refine ⟨hsec, ⟨τ, hτ, u₂, hu₂⟩, u₁, hu₁, ?_, hvel⟩
    by_cases hs : Sec D e.2
    · simpa only [if_pos hs] using hpos
    · simpa only [if_neg hs] using hpos)
  have hw' : (W.card : ℝ) ≤ (2 * (P.m₀ : ℝ)) * M.card := by exact_mod_cast hW
  refine ⟨W, ?_, fun i j hi hj hne h => hcover (i, j) ((hE (i, j)).2 ⟨⟨hi, hj, hne⟩, h⟩)⟩
  calc
    _ ≤ (2 * (P.m₀ : ℝ)) * M.card := hw'
    _ ≤ (2 * (P.m₀ : ℝ)) * (6 * P.C * (D.k * (sc xD N / D') / logScale N)) :=
      mul_le_mul_of_nonneg_left hMcard (by positivity)
    _ = _ := by ring

end ChaosF.Proofs

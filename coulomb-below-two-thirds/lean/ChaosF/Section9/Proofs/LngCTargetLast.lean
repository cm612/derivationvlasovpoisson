module

public import ChaosF.Section3.Proofs.RegPiece
public import ChaosF.Section9.Proofs.LngCTargetLevel

/-! # The second visit or an exceptional label (L10670–10705) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest sc live)
open S9 Set Classical

lemma lngC_target_small {N : ℕ} (hN : 2 ≤ N) {P : Pm} {D : Block N}
    {K g θ : ℝ} (hκ : 0 < P.κ) (hK : 0 ≤ K)
    (hcap : ∀ l M : ℝ, l ≤ sc (-(2 * P.κ)) N * K →
      M ≤ sc (-(2 * P.κ)) N * K → cap (N := N) P l M ≤ θ * K)
    {B : Finset VisitTest} (hB : lngC_Rare P D K g B) :
    (∀ τ ∈ B, LOk P D τ) ∧ cap (N := N) P B.card
      (g * (N * ∑ τ ∈ B, τ.mean)) ≤ θ * K := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hs : (({0} : Finset ℝ).card : ℝ) ≤ sc P.κ N := by
    simpa only [Finset.card_singleton,Nat.cast_one,sc] using Real.one_le_rpow hn hκ.le
  simpa using lngC_target_rare_cap hN hK hcap hs (fun _ => B) (fun _ _ => hB)

def lngC_FinalHit {N : ℕ} (P : Pm) (D : Block N) (H : Entries N)
    (A : ℝ → Finset VisitTest) (i : Fin N) (x : ℝ) : Prop :=
  ∃ τ ∈ A x, ∃ u, att D H (sc x N) i + sc (xT + x - xD) N ≤ u ∧ Hits P D τ u i

theorem lngC_target_last {N : ℕ} (hN : 2 ≤ N) {P : Pm} {D : Block N} {H : Entries N}
    {t D' R θ : ℝ} {S L : Finset ℝ} (hκ : 0 < P.κ) (ht : 0 ≤ D.tf)
    (hL : ∀ x, x ∈ L ↔ IsLvl N x) (hl : (L.card : ℝ) ≤ sc P.κ N)
    (hp : lngC_LevelPick D H P t D' R S) (hone : OneVisit P D)
    (K : ℝ) (hk : K = D.k * (sc xD N / D')) (hK : 0 ≤ K)
    (hcap : ∀ l M : ℝ, l ≤ sc (-(2 * P.κ)) N * K →
      M ≤ sc (-(2 * P.κ)) N * K → cap (N := N) P l M ≤ θ * K) :
    ∃ (E : Finset (Fin N)) (A : ℝ → Finset VisitTest), (E.card : ℝ) ≤ 3 * θ * K ∧
      (∀ x, IsLvl N x → FinalList P D D' x (A x) ∧
        ∀ τ ∈ A x, τ.B / τ.U ≤ sc (-2*P.κ) N * sc (xT+x-xD) N) ∧
      ∀ i, i ∉ D.O → i ∉ E → ∀ U ∈ S,
        let F := fun x s => lngC_Portion D H t R (D' / sc (P.κ/1000) N) U x s i
        (Sec D i → ¬ F xf 0) ∧ ¬ F xe 0 ∧
        ∀ x, IsLvl N x → F x (att D H (sc x N) i + sc (xT+x-xD) N) →
          lngC_FinalHit P D H A i x := by
  subst K
  have hef : xe ≤ xf := by norm_num [xe,xf,eta]
  have hdf : xD ≤ xf := by norm_num [xD,xf,eta]
  obtain ⟨_,B₁,_,_,hb₁,h₁⟩ := hp xf ⟨hef,le_rfl⟩ (sc xrho N) True
    (Or.inr ⟨rfl,rfl⟩) (fun _ => 0) (fun _ => le_rfl)
  obtain ⟨_,B₂,_,_,hb₂,h₂⟩ := hp xe ⟨le_rfl,hef⟩ 1 True
    (Or.inl ⟨rfl,fun _ => rfl⟩) (fun _ => 0) (fun _ => le_rfl)
  let s (x : ℝ) (i : Fin N) := att D H (sc x N) i + sc (xT+x-xD) N
  have hchoose (x : ℝ) (hx : IsLvl N x) :=
    hp x ⟨hx.1.1,hx.1.2.trans hdf⟩ 1 False (Or.inl ⟨rfl,False.elim⟩) (s x)
      (fun i => add_nonneg (lngC_target_att_nonneg H i ht x)
        (Real.rpow_nonneg (Nat.cast_nonneg N) _))
  choose! A B hA hsep hb hh using hchoose
  obtain ⟨ho₁,hc₁⟩ := lngC_target_small hN hκ hK hcap hb₁
  obtain ⟨ho₂,hc₂⟩ := lngC_target_small hN hκ hK hcap hb₂
  obtain ⟨ho₃,hc₃⟩ := lngC_target_rare_cap hN hK hcap hl B
    (fun x hx => hb x ((hL x).mp hx))
  rw [one_mul] at hc₂ hc₃
  let E₁ := live D.O fun i => Sec D i ∧ ∃ τ ∈ B₁, ∃ u, Hits P D τ u i
  let E₂ := live D.O fun i => ∃ τ ∈ B₂, ∃ u, Hits P D τ u i
  let E₃ := live D.O fun i => ∃ τ ∈ L.biUnion B, ∃ u, Hits P D τ u i
  refine ⟨E₁ ∪ E₂ ∪ E₃, A, ?_, fun x hx => ⟨hA x hx,hsep x hx⟩, ?_⟩
  · have h₁' : (E₁.card : ℝ) ≤ _ := (hone B₁ ho₁).2.trans hc₁
    have h₂' : (E₂.card : ℝ) ≤ _ := (hone B₂ ho₂).1.trans hc₂
    have h₃' : (E₃.card : ℝ) ≤ _ := (hone _ ho₃).1.trans hc₃
    have h : ((E₁ ∪ E₂ ∪ E₃).card : ℝ) ≤ E₁.card + (E₂.card : ℝ) + E₃.card := by
      exact_mod_cast (Finset.card_union_le _ E₃).trans
        (Nat.add_le_add_right (Finset.card_union_le E₁ E₂) _)
    linarith
  intro i hi he U hU F
  simp only [Finset.mem_union, not_or] at he
  refine ⟨?_,?_,?_⟩
  · intro hsec hf
    have hv := (h₁ U hU i hf).resolve_right (fun h => h.1 trivial)
    exact he.1.1 (rp_mem_live _ _ i hi ⟨hsec,hv⟩)
  · intro hf
    have hv := (h₂ U hU i hf).resolve_right (fun h => h.1 trivial)
    exact he.1.2 (rp_mem_live _ _ i hi hv)
  intro x hx hf
  rcases hh x hx U hU i hf with ⟨τ,hτ,u,hhit⟩ | ⟨_,hgood⟩
  · exact (he.2 (rp_mem_live _ _ i hi ⟨τ,
      Finset.mem_biUnion.mpr ⟨x,(hL x).mpr hx,hτ⟩,u,hhit⟩)).elim
  exact hgood

end ChaosF.Proofs

module

public import ChaosF.Section9.Proofs.LngCPartDirect
public import ChaosF.Section9.Proofs.LngCPartSlabs

/-! # Uniform counts over the finite speed grid of a single row -/

@[expose] public section
namespace ChaosF.Proofs

open S3 (Block sc live)
open S9 Set Classical

variable {N : ℕ} {D : Block N} {P : Pm} {a b M v ρ : ℝ}

lemma lngC_part_live {O : Finset (Fin N)} {Q : Fin N → Prop} {i : Fin N} :
    i ∈ live O Q ↔ i ∉ O ∧ Q i := by simp [live]

def lngC_PartGood (D : Block N) (G : Finset ℝ) (a b M : ℝ) (i : Fin N) : Prop :=
  ∀ x ∈ G, ((lngC_part_set D a b x i).card : ℝ) ≤ sc (M-x-100*lngC_part_δ) N

theorem lngC_part_row_bound (hr : lngC_PartRow a b M v ρ) (sec : Bool)
    (hρ : (if sec then xrho else 0) = ρ) :
    ∃ G Z : Finset ℝ, (∀ x∈G, x∈Icc 0 v) ∧
      (∀ y∈Icc 0 v, ∃ x∈G, y≤x ∧ x≤y+lngC_part_δ) ∧
      (∀ ξ∈Z, 0<ξ) ∧ ∀ P : Pm, 0<P.κ → 0<P.C → Z ⊆ P.𝒵 →
      ∀ θ : ℝ, 0<θ → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ D : Block N, lngC_PartBase P D →
        likelihoodScale N ≤ D.k →
        ((live D.O (fun i => (sec = true → Sec D i) ∧ ¬ lngC_PartGood D G a b M i)).card:ℝ)
          ≤ θ * D.k := by
  obtain ⟨G,hG,hgrid⟩ := lngC_part_grid 0 v lngC_part_δ lngC_part_δ_pos
  obtain ⟨Z,hZ,hcase⟩ := lngC_part_regimes hr G hG
  refine ⟨G,Z,hG,hgrid,hZ,?_⟩
  intro P hκ hP hsub θ hθ
  let θ' := θ / ((G.card:ℝ)+1)
  have hθ' : 0<θ' := by unfold θ'; positivity
  obtain ⟨N₀,hslab⟩ := lngC_part_slabs P hκ hP θ' hθ'
  refine ⟨N₀,?_⟩
  intro N hN D H hk
  have hk0 : 0 ≤ D.k := le_trans (by unfold likelihoodScale; positivity) hk
  let E (x : ℝ) := live D.O (fun i => (sec = true → Sec D i) ∧
    sc (M-x-100*lngC_part_δ) N < ((lngC_part_set D a b x i).card:ℝ))
  have hsmall (x : ℝ) (hx : x∈G) : ((E x).card:ℝ) ≤ θ' * D.k := by
    rcases hcase x hx with ⟨r,hdir⟩|⟨ξ,hξ,z,hs⟩
    · have hem : E x = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        have h := (lngC_part_live.mp hi).2.2
        exact h.not_ge ((lngC_part_direct H hr (hG x hx) hdir i).trans
          (dps_sc_mono (le_trans (by decide) H.n) (by linarith only [lngC_part_δ_pos])))
      rw [hem, Finset.card_empty, Nat.cast_zero]
      positivity
    · exact hslab N hN D H hk hr (hG x hx) hs (hsub hξ) (E x)
        (fun _ hi => Finset.mem_compl.mpr (lngC_part_live.mp hi).1)
        sec hρ (fun h _ hi => (lngC_part_live.mp hi).2.1 h)
        (fun _ hi => (lngC_part_live.mp hi).2.2.le)
  have hbad : live D.O (fun i => (sec = true → Sec D i) ∧ ¬ lngC_PartGood D G a b M i)
      ⊆ G.biUnion E := by
    intro i hi
    obtain ⟨hi,hsec,hng⟩ := lngC_part_live.mp hi
    unfold lngC_PartGood at hng
    push Not at hng
    obtain ⟨x,hx,hh⟩ := hng
    exact Finset.mem_biUnion.mpr ⟨x,hx,lngC_part_live.mpr ⟨hi,hsec,hh⟩⟩
  calc
    _ ≤ ∑ x∈G, ((E x).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hbad).trans Finset.card_biUnion_le
    _ ≤ ∑ _x∈G, θ'*D.k := Finset.sum_le_sum hsmall
    _ = G.card * (θ'*D.k) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((G.card:ℝ)+1) * (θ'*D.k) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = θ*D.k := by
      rw [← mul_assoc, mul_comm _ θ', div_mul_cancel₀ θ (by positivity)]

end ChaosF.Proofs

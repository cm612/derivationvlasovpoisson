module

public import ChaosF.Section9.Proofs.LngCPartEstimate

/-! # A finite family of tests fixed before the long-block parameters -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (Block Entries sc live)
open S9 Set Classical

structure lngC_PartIndex where
  a : ℝ
  b : ℝ
  M : ℝ
  v : ℝ
  sec : Bool

def lngC_PartValid (r : lngC_PartIndex) : Prop :=
  lngC_PartRow r.a r.b r.M r.v (if r.sec then xrho else 0)

def lngC_PartPass {N : ℕ} (r : lngC_PartIndex) (D : Block N) (H : Entries N) (i : Fin N) : Prop :=
  (r.sec = true → Sec D i) → lngC_PartEstimate D H r.a r.b r.M r.v i

theorem lngC_part_index (r : lngC_PartIndex) (hr : lngC_PartValid r) :
    ∃ Z : Finset ℝ, (∀ ξ∈Z, 0<ξ) ∧ ∀ P : Pm, 0<P.κ → 0<P.C → Z ⊆ P.𝒵 →
    ∀ θ : ℝ, 0<θ → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {T pad : ℝ} {f : ℝ → Phase → ℝ}
      (D : Block N), lngC_PartBase P D → Physical D T pad f → likelihoodScale N ≤ D.k →
      ∀ H : Entries N, IsHistory D H → lngC_PartMotion D H →
        ((live D.O (fun i => ¬lngC_PartPass r D H i)).card:ℝ) ≤ θ*D.k := by
  obtain ⟨G,Z,hG,hg,hZ,ht⟩ := lngC_part_row_bound hr r.sec rfl
  obtain ⟨n,he⟩ := lngC_part_estimate G hG hg hr
  refine ⟨Z,hZ,?_⟩
  intro P hκ hP hsub θ hθ
  obtain ⟨n',hc⟩ := ht P hκ hP hsub θ hθ
  refine ⟨max n n',?_⟩
  intro N hN T pad f D A hD hk H hH hv
  refine le_trans ?_ (hc N (by omega) D A hk)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  obtain ⟨ho,hbad⟩ := lngC_part_live.mp hi
  unfold lngC_PartPass at hbad
  push Not at hbad
  exact lngC_part_live.mpr ⟨ho,hbad.1,fun h => hbad.2 (he N (by omega) D A hD H hH hv i h)⟩

theorem lngC_part_family (R : Finset lngC_PartIndex) (hr : ∀ r ∈ R, lngC_PartValid r) :
    ∃ Z : Finset ℝ, (∀ ξ∈Z, 0<ξ) ∧ ∀ P : Pm, 0<P.κ → 0<P.C → Z ⊆ P.𝒵 →
    ∀ θ : ℝ, 0<θ → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {T pad : ℝ} {f : ℝ → Phase → ℝ}
      (D : Block N), lngC_PartBase P D → Physical D T pad f → likelihoodScale N ≤ D.k →
      ∀ H : Entries N, IsHistory D H → lngC_PartMotion D H →
        ((live D.O (fun i => ¬∀ r ∈ R, lngC_PartPass r D H i)).card:ℝ) ≤ θ*D.k := by
  choose! Z hZ htest using fun r h => lngC_part_index r (hr r h)
  refine ⟨R.biUnion Z,?_,?_⟩
  · intro ξ hξ
    obtain ⟨r,hr',h⟩ := Finset.mem_biUnion.mp hξ
    exact hZ r hr' ξ h
  intro P hκ hP hsub θ hθ
  let θ' := θ/((R.card:ℝ)+1)
  have hp : 0<θ' := by unfold θ'; positivity
  choose! n hn using fun r h => htest r h P hκ hP
    ((Finset.subset_biUnion_of_mem Z h).trans hsub) θ' hp
  refine ⟨R.sup n,?_⟩
  intro N hN T pad f D A hD hk H hH hv
  let E (r : lngC_PartIndex) := live D.O (fun i => ¬ lngC_PartPass r D H i)
  have hbad : live D.O (fun i => ¬∀ r ∈ R, lngC_PartPass r D H i) ⊆ R.biUnion E := by
    intro i hi
    obtain ⟨ho,hno⟩ := lngC_part_live.mp hi
    push Not at hno
    obtain ⟨r,h,hb⟩ := hno
    exact Finset.mem_biUnion.mpr ⟨r,h,lngC_part_live.mpr ⟨ho,hb⟩⟩
  have hk0 : 0 ≤ D.k := le_trans (by unfold likelihoodScale; positivity) hk
  calc
    _ ≤ ∑ r∈R, ((E r).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hbad).trans Finset.card_biUnion_le
    _ ≤ ∑ _r∈R, θ'*D.k := Finset.sum_le_sum fun r h =>
      hn r h N ((Finset.le_sup h).trans hN) D A hD hk H hH hv
    _ = R.card * (θ'*D.k) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((R.card:ℝ)+1) * (θ'*D.k) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = θ*D.k := by
      rw [← mul_assoc, mul_comm _ θ', div_mul_cancel₀ θ (by positivity)]

end ChaosF.Proofs
